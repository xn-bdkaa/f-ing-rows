import OneML.Unify

/-!
# Certified answers (for `OneML/Infer.lean`)

A question `P θ g` asks for `g`, a type or what an expression stands for, given the types `θ` of the unknowns `0, …, n - 1`. An answer (`Ans`) describes all solutions: it makes
the unknowns more precise by a substitution `S`, perhaps with new unknowns, and gives `g` with unknowns. Answers can be chained (`Ans.bind`).
-/

namespace OneML.Principal

open Ty

/-- Every kind has a type. -/
def Kind.some : Kind → Ty
  | .ty => .int
  | .row _ => .nil
  | .con m => .lam m .int

theorem some_WF (K : List Kind) : ∀ κ : Kind, κ.some.WF K κ
  | .ty => trivial
  | .row _ => trivial
  | .con _ => ⟨rfl, trivial⟩

/-- All unknowns are below `n`. -/
def Den.Low (n : Nat) : Den → Prop
  | .sm t => ∀ i ∈ t.unks, i < n
  | .tc _ t => ∀ i ∈ t.unks, i < n
  | .mod r b => (∀ i ∈ r.unks, i < n) ∧ b.Low n
  | .fct _ _ Γ => Γ.Low n
  | .poly _ Γ a => Γ.Low n ∧ a.Low n
  | .nil | .tail _ => True
  | .bind d Γ => d.Low n ∧ Γ.Low n
  | .field _ d b => d.Low n ∧ b.Low n

/-- Well-kinded, with unknowns -/
def Den.PW (U : Unks) (K : List Kind) : Den → Prop
  | .sm t => PWF U K t .ty
  | .tc m t => PWF U K t .ty (some m)
  | .mod r b => PWF U K r (.row b.labels) ∧ b.PW U K
  | .fct s _ Γ => s.WF ∧ Γ.PW U K
  | .poly _ Γ a => Γ.PW U K ∧ a.PW U K
  | .nil | .tail _ => True
  | .bind d Γ => d.PW U K ∧ Γ.PW U K
  | .field l d b => l ∉ b.labels ∧ d.PW U K ∧ b.PW U K

/-- What is known about an answer: its scopes and kinds -/
abbrev Shape := Unks → Nat → Den → Prop

structure IsAns (n : Nat) (U : Unks) (O : Shape) (P : (Nat → Ty) → Den → Prop) (n' : Nat) (U' : Unks) (S : Nat → Ty) (ts : Den) : Prop where
  le : n ≤ n'
  sub : ∀ i, i < n → PWF U' (U i).1 (S i) (U i).2 ∧ ∀ k ∈ (S i).unks, k < n'
  out : O U' n' ts
  low : ts.Low n'
  sound : ∀ θ θ', Sol U θ → Sol U' θ' → (∀ i, i < n → θ i = (S i).fillIn θ') → P θ (ts.fillIn θ')
  complete : ∀ θ gs, Sol U θ → P θ gs → ∃ θ', Sol U' θ' ∧ (∀ i, i < n → θ i = (S i).fillIn θ') ∧ gs = ts.fillIn θ'

inductive Ans (n : Nat) (U : Unks) (O : Shape) (P : (Nat → Ty) → Den → Prop) where
  | ok (n' : Nat) (U' : Unks) (S : Nat → Ty) (ts : Den) (h : IsAns n U O P n' U' S ts)
  | no (h : ∀ θ gs, Sol U θ → ¬ P θ gs)

/-- The unknowns below `n` after `S`, and anything of the right kind for the others -/
def after (n : Nat) (U : Unks) (S θ' : Nat → Ty) (i : Nat) : Ty := if i < n then (S i).fillIn θ' else (U i).2.some

theorem after_eq {n : Nat} {U : Unks} {S θ' : Nat → Ty} (i : Nat) (h : i < n) : after n U S θ' i = (S i).fillIn θ' := by simp [after, h]

theorem after_sol {n : Nat} {U U' : Unks} {S θ' : Nat → Ty} (hS : ∀ i, i < n → PWF U' (U i).1 (S i) (U i).2) (h : Sol U' θ') : Sol U (after n U S θ') := by
  intro i; unfold after; split
  · next hi => exact fillIn_WF h (hS i hi)
  · exact some_WF _ _

/-- The question looks at unknowns below `n` only. -/
def Local (n : Nat) (P : (Nat → Ty) → Den → Prop) : Prop := ∀ θ θ₂ gs, (∀ i, i < n → θ i = θ₂ i) → P θ gs → P θ₂ gs

theorem fill_low {n : Nat} {θ θ' : Nat → Ty} {t : Ty} (ht : ∀ i ∈ t.unks, i < n) (h : ∀ i, i < n → θ i = θ' i) : t.fillIn θ = t.fillIn θ' :=
  fill_congr fun i hi => h i (ht i hi)

theorem Den.fill_low {n : Nat} {θ θ' : Nat → Ty} (h : ∀ i, i < n → θ i = θ' i) : ∀ {d : Den}, d.Low n → d.fillIn θ = d.fillIn θ'
  | .sm t, hd => by simp only [fillIn, Principal.fill_low (t := t) hd h]
  | .tc _ t, hd => by simp only [fillIn, Principal.fill_low (t := t) hd h]
  | .mod _ _, hd => by simp only [fillIn, Principal.fill_low hd.1 h, fill_low h hd.2]
  | .fct _ _ Γ, hd => by simp only [fillIn, fill_low (d := Γ) h hd]
  | .poly _ _ _, hd => by simp only [fillIn, fill_low h hd.1, fill_low h hd.2]
  | .nil, _ | .tail _, _ => rfl
  | .bind _ _, hd => by simp only [fillIn, fill_low h hd.1, fill_low h hd.2]
  | .field _ _ _, hd => by simp only [fillIn, fill_low h hd.1, fill_low h hd.2]

namespace Ans

variable {n : Nat} {U : Unks} {O : Shape} {P : (Nat → Ty) → Den → Prop}

def congr {Q : (Nat → Ty) → Den → Prop} (h : ∀ θ gs, Sol U θ → (P θ gs ↔ Q θ gs)) : Ans n U O P → Ans n U O Q
  | ok n' U' S ts a => ok n' U' S ts ⟨a.le, a.sub, a.out, a.low, fun θ θ' h₁ h₂ h₃ => (h θ _ h₁).mp (a.sound θ θ' h₁ h₂ h₃), fun θ gs h₁ h₂ => a.complete θ gs h₁ ((h θ gs h₁).mpr h₂)⟩
  | no a => no fun θ gs h₁ h₂ => a θ gs h₁ ((h θ gs h₁).mpr h₂)

/-- Something known -/
def pure (d : Den) (h : O U n d) (hl : d.Low n) : Ans n U O fun θ g => g = d.fillIn θ :=
  ok n U .unk d ⟨Nat.le_refl _, fun i hi => ⟨⟨List.prefix_refl _, Le_refl _⟩, fun k hk => by rw [List.mem_singleton.mp hk]; exact hi⟩, h, hl,
    fun θ θ' _ _ he => Den.fill_low (fun i hi => (he i hi).symm) hl, fun θ gs hθ hg => ⟨θ, hθ, fun _ _ => rfl, hg⟩⟩

/-- A new unknown -/
def fresh (K : List Kind) (κ : Kind) : Ans n U (fun U _ d => ∃ t, d = .sm t ∧ PWF U K t κ) fun _ g => ∃ t, g = .sm t ∧ t.WF K κ :=
  let U' : Unks := fun i => if i = n then (K, κ) else U i
  have hn : U' n = (K, κ) := by simp [U']
  have ho : ∀ i, i < n → U' i = U i := fun i h => by simp [U', show i ≠ n by omega]
  ok (n + 1) U' .unk (.sm (.unk n)) ⟨Nat.le_succ n, fun i hi => ⟨by rw [← ho i hi]; exact ⟨List.prefix_refl _, Le_refl _⟩, fun k hk => by rw [List.mem_singleton.mp hk]; omega⟩,
    ⟨_, rfl, by show (U' n).1 <+: K ∧ κ.Le (U' n).2; rw [hn]; exact ⟨List.prefix_refl _, Le_refl _⟩⟩, fun k hk => by rw [List.mem_singleton.mp hk]; omega,
    fun θ θ' _ h' _ => ⟨θ' n, rfl, by have := h' n; rw [hn] at this; exact this⟩,
    fun θ gs hθ ⟨t, hg, ht⟩ => ⟨fun i => if i = n then t else θ i, fun i => by
        by_cases hi : i = n
        · subst hi; rw [hn]; simpa using ht
        · simp only [U', hi, ite_false]; exact hθ i,
      fun i hi => by simp [Ty.fillIn, show i ≠ n by omega], by rw [hg]; simp [Den.fillIn, Ty.fillIn]⟩⟩

/-- Equations -/
def solveAll (E : List Eqn) (hE : ∀ e ∈ E, e.OK U ∧ ∀ i, i ∈ e.lhs.unks ∨ i ∈ e.rhs.unks → i < n) : Ans n U (fun _ _ d => d = .nil) fun θ g => g = .nil ∧ ∀ e ∈ E, e.Holds θ :=
  match solve (E.flatMap fun e => e.lhs.labs ++ e.rhs.labs) (List.range n) U E fun e he =>
      ⟨(hE e he).1, fun i hi => List.mem_range.mpr ((hE e he).2 i hi), fun l hl => List.mem_flatMap.mpr ⟨e, he, List.mem_append.mpr hl⟩⟩ with
  | .sol U' S g => ok n U' S .nil ⟨Nat.le_refl _, fun i hi => ⟨g.wf i, fun k hk => by
        rcases g.bound i k hk with rfl | ⟨e, he, h⟩
        · exact hi
        · exact (hE e he).2 k h⟩, rfl, trivial,
      fun θ θ' _ h' he => ⟨rfl, fun e hm => by
        have := g.sound θ' h' e hm
        unfold Eqn.Holds at this ⊢
        rw [fill_low (fun i hi => (hE e hm).2 i (.inl hi)) he, fill_low (fun i hi => (hE e hm).2 i (.inr hi)) he]; exact this⟩,
      fun θ gs hθ ⟨hg, h⟩ => by obtain ⟨θ', h₁, h₂⟩ := g.complete θ hθ h; exact ⟨θ', h₁, fun i _ => h₂ i, hg⟩⟩
  | .none g => no fun θ _ hθ h => g θ hθ h.2

theorem fill_after {n' : Nat} {U' : Unks} {S : Nat → Ty} (hS : ∀ i, i < n → PWF U' (U i).1 (S i) (U i).2) (θ' : Nat → Ty) {K : List Kind} :
    ∀ {t : Ty} {κ : Kind} {o : Option Nat}, PWF U K t κ o → (∀ i ∈ t.unks, i < n) → (t.fillIn S).fillIn θ' = t.fillIn (after n U S θ') := by
  intro t κ o h hl
  -- `S` is well-kinded below `n`; above, take the unknown's own kind
  let S' : Nat → Ty := fun i => if i < n then S i else (U i).2.some
  have some_PWF : ∀ (K : List Kind) (κ : Kind), PWF U' K κ.some κ := fun K κ => by cases κ <;> trivial
  have hS' : ∀ i, PWF U' (U i).1 (S' i) (U i).2 := fun i => by
    by_cases hi : i < n
    · simp only [S', hi, ite_true]; exact hS i hi
    · simp only [S', hi, ite_false]; exact some_PWF _ _
  rw [fill_low (θ' := S') hl fun i hi => by simp [S', hi], fill_fill hS' θ' h]
  refine fill_congr fun i hi => ?_
  simp [S', after, hl i hi]

/-- The answer to a question, and to the next one, which may use it -/
def combine {O₂ : Shape} {P₂ : (Nat → Ty) → Den → Den → Prop} (hl : ∀ gs, Local n fun θ => P₂ θ gs) {n₁ : Nat} {U₁ : Unks} {S₁ : Nat → Ty} {ts : Den}
    (a : IsAns n U O P n₁ U₁ S₁ ts) : Ans n₁ U₁ O₂ (fun θ' => P₂ (after n U S₁ θ') (ts.fillIn θ')) → Ans n U O₂ fun θ hs => ∃ gs, P θ gs ∧ P₂ θ gs hs
  | no b => no fun θ hs hθ ⟨gs, h₁, h₂⟩ => by
      obtain ⟨θ', h₃, h₄, rfl⟩ := a.complete θ gs hθ h₁
      exact b θ' hs h₃ (hl _ θ _ hs (fun i hi => by rw [after_eq i hi]; exact h₄ i hi) h₂)
  | ok n₂ U₂ S₂ us b => ok n₂ U₂ (fun i => (S₁ i).fillIn S₂) us
      ⟨Nat.le_trans a.le b.le, fun i hi => by
          have h₁ := a.sub i hi
          refine ⟨?_, fun k hk => ?_⟩
          · -- filling in `S₂`, which is well-kinded for the unknowns that occur
            have some_PWF : ∀ (K : List Kind) (κ : Kind), PWF U₂ K κ.some κ := fun K κ => by cases κ <;> trivial
            rw [fill_low (θ' := fun j => if j < n₁ then S₂ j else (U₁ j).2.some) h₁.2 fun j hj => by simp [hj]]
            refine h₁.1.fill fun j => ?_
            by_cases hj : j < n₁
            · simp only [hj, ite_true]; exact (b.sub j hj).1
            · simp only [hj, ite_false]; exact some_PWF _ _
          · obtain ⟨j, h₂, h₃⟩ := unks_fill hk; exact (b.sub j (h₁.2 j h₂)).2 k h₃,
        b.out, b.low, fun θ θ' hθ h' he => by
          have h₁ := after_sol (n := n₁) (fun i hi => (b.sub i hi).1) h'
          have e : ∀ i, i < n → θ i = (S₁ i).fillIn (after n₁ U₁ S₂ θ') := fun i hi => by
            rw [he i hi]; exact fill_after (n' := n₂) (fun i hi => (b.sub i hi).1) θ' (a.sub i hi).1 (a.sub i hi).2
          refine ⟨_, a.sound θ _ hθ h₁ e, ?_⟩
          exact hl _ _ θ _ (fun i hi => by rw [after_eq i hi]; exact (e i hi).symm) (b.sound _ θ' h₁ h' fun i hi => after_eq i hi),
        fun θ hs hθ ⟨gs, h₁, h₂⟩ => by
          obtain ⟨θ₁, h₃, h₄, rfl⟩ := a.complete θ gs hθ h₁
          obtain ⟨θ₂, h₅, h₆, rfl⟩ := b.complete θ₁ hs h₃ (hl _ θ _ hs (fun i hi => by rw [after_eq i hi]; exact h₄ i hi) h₂)
          refine ⟨θ₂, h₅, fun i hi => ?_, rfl⟩
          have ha := after_sol (n := n₁) (fun i hi => (b.sub i hi).1) h₅
          rw [h₄ i hi, fill_after (n' := n₂) (fun i hi => (b.sub i hi).1) θ₂ (a.sub i hi).1 (a.sub i hi).2]
          exact fill_low (a.sub i hi).2 fun j hj => by rw [after_eq j hj]; exact h₆ j hj⟩

/-- Two questions, one after the other. The second may give up. -/
def bindO {O₂ : Shape} {P₂ : (Nat → Ty) → Den → Den → Prop} (hl : ∀ gs, Local n fun θ => P₂ θ gs) :
    Ans n U O P → (∀ n' U' S ts, IsAns n U O P n' U' S ts → Option (Ans n' U' O₂ fun θ' => P₂ (after n U S θ') (ts.fillIn θ'))) →
      Option (Ans n U O₂ fun θ hs => ∃ gs, P θ gs ∧ P₂ θ gs hs)
  | no a, _ => some (no fun θ _ hθ ⟨gs, h, _⟩ => a θ gs hθ h)
  | ok n₁ U₁ S₁ ts a, k => (k n₁ U₁ S₁ ts a).map (combine hl a)

def bind {O₂ : Shape} {P₂ : (Nat → Ty) → Den → Den → Prop} (hl : ∀ gs, Local n fun θ => P₂ θ gs) :
    Ans n U O P → (∀ n' U' S ts, IsAns n U O P n' U' S ts → Ans n' U' O₂ fun θ' => P₂ (after n U S θ') (ts.fillIn θ')) → Ans n U O₂ fun θ hs => ∃ gs, P θ gs ∧ P₂ θ gs hs
  | no a, _ => no fun θ _ hθ ⟨gs, h, _⟩ => a θ gs hθ h
  | ok n₁ U₁ S₁ ts a, k => combine hl a (k n₁ U₁ S₁ ts a)

end Ans

/-! ## Patterns under a substitution -/

theorem Den.fillIn_labels' (S : Nat → Ty) (d : Den) : (d.fillIn S).labels = d.labels := Den.fillIn_labels S d

section
variable {n n' : Nat} {U U' : Unks} {S : Nat → Ty}

/-- `S` as in an answer -/
def IsSub (n : Nat) (U : Unks) (n' : Nat) (U' : Unks) (S : Nat → Ty) : Prop := ∀ i, i < n → PWF U' (U i).1 (S i) (U i).2 ∧ ∀ k ∈ (S i).unks, k < n'

theorem sub_PWF (hS : IsSub n U n' U' S) {K : List Kind} {t : Ty} {κ : Kind} {o : Option Nat} (h : PWF U K t κ o) (hl : ∀ i ∈ t.unks, i < n) : PWF U' K (t.fillIn S) κ o := by
  rw [Principal.fill_low (θ' := fun j => if j < n then S j else (U j).2.some) hl fun j hj => by simp [hj]]
  refine h.fill fun j => ?_
  by_cases hj : j < n
  · simp only [hj, ite_true]; exact (hS j hj).1
  · simp only [hj, ite_false]; cases (U j).2 <;> trivial

theorem sub_low (hS : IsSub n U n' U' S) {t : Ty} (hl : ∀ i ∈ t.unks, i < n) : ∀ i ∈ (t.fillIn S).unks, i < n' := fun i hi => by
  obtain ⟨j, h₁, h₂⟩ := unks_fill hi; exact (hS j (hl j h₁)).2 i h₂

theorem Den.sub_PW (hS : IsSub n U n' U' S) {K : List Kind} : ∀ {d : Den}, d.PW U K → d.Low n → (d.fillIn S).PW U' K
  | .sm _, h, hl => sub_PWF hS h hl
  | .tc _ _, h, hl => sub_PWF hS h hl
  | .mod _ _, h, hl => ⟨by rw [fillIn_labels]; exact sub_PWF hS h.1 hl.1, sub_PW hS h.2 hl.2⟩
  | .fct _ _ Γ, h, hl => ⟨h.1, sub_PW (d := Γ) hS h.2 hl⟩
  | .poly _ _ _, h, hl => ⟨sub_PW hS h.1 hl.1, sub_PW hS h.2 hl.2⟩
  | .nil, _, _ | .tail _, _, _ => trivial
  | .bind _ _, h, hl => ⟨sub_PW hS h.1 hl.1, sub_PW hS h.2 hl.2⟩
  | .field _ _ _, h, hl => ⟨by rw [fillIn_labels]; exact h.1, sub_PW hS h.2.1 hl.1, sub_PW hS h.2.2 hl.2⟩

theorem Den.sub_low (hS : IsSub n U n' U' S) : ∀ {d : Den}, d.Low n → (d.fillIn S).Low n'
  | .sm _, hl => Principal.sub_low hS hl
  | .tc _ _, hl => Principal.sub_low hS hl
  | .mod _ _, hl => ⟨Principal.sub_low hS hl.1, sub_low hS hl.2⟩
  | .fct _ _ Γ, hl => sub_low (d := Γ) hS hl
  | .poly _ _ _, hl => ⟨sub_low hS hl.1, sub_low hS hl.2⟩
  | .nil, _ | .tail _, _ => trivial
  | .bind _ _, hl => ⟨sub_low hS hl.1, sub_low hS hl.2⟩
  | .field _ _ _, hl => ⟨sub_low hS hl.1, sub_low hS hl.2⟩

theorem Den.fill_after (hS : IsSub n U n' U' S) (θ' : Nat → Ty) {K : List Kind} : ∀ {d : Den}, d.PW U K → d.Low n → (d.fillIn S).fillIn θ' = d.fillIn (after n U S θ')
  | .sm t, h, hl => by simp only [fillIn, Ans.fill_after (n' := n') (fun i hi => (hS i hi).1) θ' (t := t) (κ := .ty) h hl]
  | .tc _ t, h, hl => by simp only [fillIn, Ans.fill_after (n' := n') (fun i hi => (hS i hi).1) θ' (t := t) (κ := .ty) h hl]
  | .mod _ _, h, hl => by simp only [fillIn, Ans.fill_after (n' := n') (fun i hi => (hS i hi).1) θ' h.1 hl.1, fill_after hS θ' h.2 hl.2]
  | .fct _ _ Γ, h, hl => by simp only [fillIn, fill_after (d := Γ) hS θ' h.2 hl]
  | .poly _ _ _, h, hl => by simp only [fillIn, fill_after hS θ' h.1 hl.1, fill_after hS θ' h.2 hl.2]
  | .nil, _, _ | .tail _, _, _ => rfl
  | .bind _ _, h, hl => by simp only [fillIn, fill_after hS θ' h.1 hl.1, fill_after hS θ' h.2 hl.2]
  | .field _ _ _, h, hl => by simp only [fillIn, fill_after hS θ' h.2.1 hl.1, fill_after hS θ' h.2.2 hl.2]

theorem Den.fill_WF {θ : Nat → Ty} (hθ : Sol U θ) {K : List Kind} : ∀ {d : Den}, d.PW U K → (d.fillIn θ).WF K
  | .sm t, h => fillIn_WF (t := t) (κ := .ty) hθ h
  | .tc _ t, h => fillIn_WF (t := t) (κ := .ty) hθ h
  | .mod _ _, h => ⟨by rw [fillIn_labels]; exact fillIn_WF hθ h.1, fill_WF hθ h.2⟩
  | .fct _ _ Γ, h => ⟨h.1, fill_WF (d := Γ) hθ h.2⟩
  | .poly _ _ _, h => ⟨fill_WF hθ h.1, fill_WF hθ h.2⟩
  | .nil, _ | .tail _, _ => trivial
  | .bind _ _, h => ⟨fill_WF hθ h.1, fill_WF hθ h.2⟩
  | .field _ _ _, h => ⟨by rw [fillIn_labels]; exact h.1, fill_WF hθ h.2.1, fill_WF hθ h.2.2⟩

theorem Den.PW.of_prefix {K K' : List Kind} (hK : K <+: K') : ∀ {d : Den}, d.PW U K → d.PW U K'
  | .sm t, h => PWF.of_prefix (t := t) (κ := .ty) hK h
  | .tc _ t, h => PWF.of_prefix (t := t) (κ := .ty) hK h
  | .mod _ _, h => ⟨PWF.of_prefix hK h.1, h.2.of_prefix hK⟩
  | .fct _ _ Γ, h => ⟨h.1, PW.of_prefix (d := Γ) hK h.2⟩
  | .poly _ _ _, h => ⟨h.1.of_prefix hK, h.2.of_prefix hK⟩
  | .nil, _ | .tail _, _ => trivial
  | .bind _ _, h => ⟨h.1.of_prefix hK, h.2.of_prefix hK⟩
  | .field _ _ _, h => ⟨h.1, h.2.1.of_prefix hK, h.2.2.of_prefix hK⟩

end

/-! ## Expecting a shape -/

theorem PWF.congr {n : Nat} {U U' : Unks} (h : ∀ i, i < n → U' i = U i) {K : List Kind} : ∀ {t : Ty} {κ : Kind} {o : Option Nat}, PWF U K t κ o → (∀ i ∈ t.unks, i < n) → PWF U' K t κ o
  | .int, .ty, _, _, _ | .bool, .ty, _, _, _ | .nil, .row _, _, _, _ => trivial
  | .con _, .ty, _, h, _ | .con _, .con _, _, h, _ | .bv _ _, .ty, _, h, _ => h
  | .con _, .row _, _, h, _ => h
  | .unk i, κ, _, h', hl => by show (U' i).1 <+: K ∧ κ.Le (U' i).2; rw [h i (hl i (List.mem_singleton.mpr rfl))]; exact h'
  | .arr _ _, .ty, _, h', hl => ⟨h'.1.congr h fun i hi => hl i (List.mem_append_left _ hi), h'.2.congr h fun i hi => hl i (List.mem_append_right _ hi)⟩
  | .typ a, .ty, _, h', hl => PWF.congr (t := a) (κ := .ty) h h' hl
  | .rcd a, .ty, _, h', hl => PWF.congr (t := a) (κ := .row []) h h' hl
  | .cons _ _ _, .row _, _, h', hl => ⟨h'.1, h'.2.1.congr h fun i hi => hl i (List.mem_append_left _ hi), h'.2.2.congr h fun i hi => hl i (List.mem_append_right _ hi)⟩
  | .app _ _, .ty, _, h', hl => ⟨h'.1, h'.2.congr h hl⟩
  | .lam _ a, .con _, _, h', hl => ⟨h'.1, PWF.congr (t := a) (κ := .ty) h h'.2 hl⟩

/-- Equations are between types or rows. -/
class Kind.NotCon (κ : Kind) : Prop where
  ne : κ.NC

instance : Kind.NotCon .ty := ⟨by simp⟩
instance (ls : List String) : Kind.NotCon (.row ls) := ⟨by simp⟩

/-- `t`, of kind `κ` in scope `K'`, should have the shape `f a b`, with `a` and `b` in scope `K`. The meaning of `f a b` is `g` of the meanings. -/
def expect {n : Nat} {U : Unks} (K K' : List Kind) (κ κ₁ κ₂ : Kind) [hκ : κ.NotCon] (t : Ty) (f g : Ty → Ty → Ty) (ht : PWF U K' t κ) (hl : ∀ i ∈ t.unks, i < n)
    (hf : ∀ U a b, PWF U K a κ₁ → PWF U K b κ₂ → PWF U K' (f a b) κ) (hu : ∀ a b i, i ∈ (f a b).unks → i ∈ a.unks ∨ i ∈ b.unks)
    (hg : ∀ a b θ, (f a b).fillIn θ = g (a.fillIn θ) (b.fillIn θ)) :
    Ans n U (fun U _ d => ∃ a b, d = .bind (.sm a) (.sm b) ∧ PWF U K a κ₁ ∧ PWF U K b κ₂)
      fun θ d => ∃ a b, d = .bind (.sm a) (.sm b) ∧ a.WF K κ₁ ∧ b.WF K κ₂ ∧ t.fillIn θ = g a b :=
  let U₂ : Unks := fun i => if i = n then (K, κ₁) else if i = n + 1 then (K, κ₂) else U i
  have e₁ : U₂ n = (K, κ₁) := by simp [U₂]
  have e₂ : U₂ (n + 1) = (K, κ₂) := by simp [U₂]
  have e₀ : ∀ i, i < n → U₂ i = U i := fun i h => by simp [U₂, show i ≠ n by omega, show i ≠ n + 1 by omega]
  have ht₂ : PWF U₂ K' t κ := ht.congr e₀ hl
  let e : Eqn := ⟨K', κ, t, f (.unk n) (.unk (n + 1))⟩
  have ok₂ : e.OK U₂ := ⟨ht₂, hf U₂ _ _ (by show (U₂ n).1 <+: K ∧ κ₁.Le (U₂ n).2; rw [e₁]; exact ⟨List.prefix_refl _, Le_refl _⟩)
    (by show (U₂ (n + 1)).1 <+: K ∧ κ₂.Le (U₂ (n + 1)).2; rw [e₂]; exact ⟨List.prefix_refl _, Le_refl _⟩), hκ.ne⟩
  have low₂ : ∀ k, k ∈ e.lhs.unks ∨ k ∈ e.rhs.unks → k < n + 2 := fun k hk => by
    rcases hk with hk | hk
    · have := hl k hk; omega
    · rcases hu _ _ k hk with h | h <;> (rw [List.mem_singleton.mp h]; omega)
  match solve (e.lhs.labs ++ e.rhs.labs) (List.range (n + 2)) U₂ [e] fun e' he' => by
      obtain rfl := List.mem_singleton.mp he'
      exact ⟨ok₂, fun i hi => List.mem_range.mpr (low₂ i hi), fun l hl => List.mem_append.mpr hl⟩ with
  | .sol U' S g₁ =>
    have bd : ∀ i, i < n + 2 → ∀ k ∈ (S i).unks, k < n + 2 := fun i hi k hk => by
      rcases g₁.bound i k hk with rfl | ⟨e', he', h⟩
      · exact hi
      · obtain rfl := List.mem_singleton.mp he'; exact low₂ k h
    .ok (n + 2) U' S (.bind (.sm (S n)) (.sm (S (n + 1)))) ⟨by omega, fun i hi => ⟨by rw [← e₀ i hi]; exact g₁.wf i, bd i (by omega)⟩,
      ⟨_, _, rfl, by have := g₁.wf n; rwa [e₁] at this, by have := g₁.wf (n + 1); rwa [e₂] at this⟩, ⟨bd n (by omega), bd (n + 1) (by omega)⟩,
      fun θ θ' hθ h' he => ⟨_, _, rfl, by have := fillIn_WF h' (g₁.wf n); rwa [e₁] at this, by have := fillIn_WF h' (g₁.wf (n + 1)); rwa [e₂] at this, by
        have := g₁.sound θ' h' e (List.mem_singleton.mpr rfl)
        unfold Eqn.Holds at this
        rw [show e.rhs = f (.unk n) (.unk (n + 1)) from rfl, hg] at this
        rw [fill_low hl he]; exact this⟩,
      fun θ d hθ ⟨a, b, hd, ha, hb, h⟩ => by
        let θ₂ : Nat → Ty := fun i => if i = n then a else if i = n + 1 then b else θ i
        have hθ₂ : Sol U₂ θ₂ := fun i => by
          by_cases h₁ : i = n
          · subst h₁; rw [e₁]; simpa [θ₂] using ha
          · by_cases h₂ : i = n + 1
            · subst h₂; rw [e₂]; simpa [θ₂] using hb
            · simp only [U₂, θ₂, h₁, h₂, ite_false]; exact hθ i
        have low : ∀ i, i < n → θ i = θ₂ i := fun i hi => by simp [θ₂, show i ≠ n by omega, show i ≠ n + 1 by omega]
        obtain ⟨θ', h₁, h₂⟩ := g₁.complete θ₂ hθ₂ fun e' he' => by
          obtain rfl := List.mem_singleton.mp he'
          show t.fillIn θ₂ = (f _ _).fillIn θ₂
          rw [hg, ← fill_low hl low, h]; simp [fillIn, θ₂]
        refine ⟨θ', h₁, fun i hi => by rw [low i hi]; exact h₂ i, ?_⟩
        rw [hd]; simp only [Den.fillIn, ← h₂]; simp [θ₂]⟩
  | .none g₁ => .no fun θ d hθ ⟨a, b, hd, ha, hb, h⟩ => by
      let θ₂ : Nat → Ty := fun i => if i = n then a else if i = n + 1 then b else θ i
      have hθ₂ : Sol U₂ θ₂ := fun i => by
        by_cases h₁ : i = n
        · subst h₁; rw [e₁]; simpa [θ₂] using ha
        · by_cases h₂ : i = n + 1
          · subst h₂; rw [e₂]; simpa [θ₂] using hb
          · simp only [U₂, θ₂, h₁, h₂, ite_false]; exact hθ i
      refine g₁ θ₂ hθ₂ fun e' he' => ?_
      obtain rfl := List.mem_singleton.mp he'
      show t.fillIn θ₂ = (f _ _).fillIn θ₂
      have low : ∀ i, i < n → θ i = θ₂ i := fun i hi => by simp [θ₂, show i ≠ n by omega, show i ≠ n + 1 by omega]
      rw [hg, ← fill_low hl low, h]; simp [fillIn, θ₂]

end OneML.Principal
