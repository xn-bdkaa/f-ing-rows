import OneML.Answers

/-!
# Pieces of the inference algorithm (for `OneML/Infer.lean`)

`down`: what an expression stands for must not mention constants that are out of scope. `resolve`: what a written type means.
-/

namespace OneML.Principal

open Ty

theorem has_iff {e : ExpF} {K : List Kind} {Γ : Den} {ns : List Kind} {d : Den} : Typing.has e K Γ ns d ↔ (Step Typing).has e K Γ ns d :=
  ⟨typing_elim.1 _ _ _ _ _, typing_intro.1 _ _ _ _ _⟩

theorem mat_iff {s : SigF} {K : List Kind} {Γ a : Den} {own : Nat → Ty} : Typing.mat s K Γ a own ↔ (Step Typing).mat s K Γ a own :=
  ⟨typing_elim.2 _ _ _ _ _, typing_intro.2 _ _ _ _ _⟩

/-! ## Unknowns of what an expression stands for -/

namespace Den

def unks : Den → List Nat
  | .sm t => t.unks
  | .tc _ t => t.unks
  | .mod r b => r.unks ++ b.unks
  | .fct _ _ Γ => Γ.unks
  | .poly _ Γ a => Γ.unks ++ a.unks
  | .nil | .tail _ => []
  | .bind d Γ => d.unks ++ Γ.unks
  | .field _ d b => d.unks ++ b.unks

def belowB (n : Nat) : Den → Bool
  | .sm t => t.belowB n
  | .tc _ t => t.belowB n
  | .mod r b => r.belowB n && b.belowB n
  | .fct _ _ Γ => Γ.belowB n
  | .poly _ Γ a => Γ.belowB n && a.belowB n
  | .nil | .tail _ => true
  | .bind d Γ => d.belowB n && Γ.belowB n
  | .field _ d b => d.belowB n && b.belowB n

theorem low_iff {n : Nat} : ∀ {d : Den}, d.Low n ↔ ∀ i ∈ d.unks, i < n
  | .sm _ => Iff.rfl
  | .tc _ _ => Iff.rfl
  | .mod _ b => by simp only [Low, unks, List.mem_append, or_imp, forall_and, low_iff (d := b)]
  | .fct _ _ Γ => low_iff (d := Γ)
  | .poly _ Γ a => by simp only [Low, unks, List.mem_append, or_imp, forall_and, low_iff (d := Γ), low_iff (d := a)]
  | .nil | .tail _ => by simp [Low, unks]
  | .bind d Γ => by simp only [Low, unks, List.mem_append, or_imp, forall_and, low_iff (d := d), low_iff (d := Γ)]
  | .field _ d b => by simp only [Low, unks, List.mem_append, or_imp, forall_and, low_iff (d := d), low_iff (d := b)]

theorem below_of_fill {θ : Nat → Ty} {n : Nat} : ∀ {d : Den}, (d.fillIn θ).Cs (· < n) → d.belowB n = true ∧ ∀ i ∈ d.unks, (θ i).Below n
  | .sm t, h => Ty.below_of_fill (t := t) (below_of_cs h)
  | .tc _ t, h => Ty.below_of_fill (t := t) (below_of_cs h)
  | .mod r b, h => by
    have h₁ := Ty.below_of_fill (t := r) (below_of_cs h.1); have h₂ := below_of_fill (d := b) h.2
    exact ⟨by simp [belowB, h₁.1, h₂.1], fun i hi => (List.mem_append.mp hi).elim (h₁.2 i) (h₂.2 i)⟩
  | .fct _ _ Γ, h => below_of_fill (d := Γ) h
  | .poly _ Γ a, h => by
    have h₁ := below_of_fill (d := Γ) h.1; have h₂ := below_of_fill (d := a) h.2
    exact ⟨by simp [belowB, h₁.1, h₂.1], fun i hi => (List.mem_append.mp hi).elim (h₁.2 i) (h₂.2 i)⟩
  | .nil, _ | .tail _, _ => ⟨rfl, by simp [unks]⟩
  | .bind d Γ, h => by
    have h₁ := below_of_fill (d := d) h.1; have h₂ := below_of_fill (d := Γ) h.2
    exact ⟨by simp [belowB, h₁.1, h₂.1], fun i hi => (List.mem_append.mp hi).elim (h₁.2 i) (h₂.2 i)⟩
  | .field _ d b, h => by
    have h₁ := below_of_fill (d := d) h.1; have h₂ := below_of_fill (d := b) h.2
    exact ⟨by simp [belowB, h₁.1, h₂.1], fun i hi => (List.mem_append.mp hi).elim (h₁.2 i) (h₂.2 i)⟩

/-- Unknowns of a well-kinded pattern have scopes inside. -/
theorem unk_info {U : Unks} {K : List Kind} {k : Nat} : ∀ {d : Den}, d.PW U K → k ∈ d.unks → (U k).1 <+: K
  | .sm t, h, h' => (Principal.unk_info (t := t) (κ := .ty) h h').1
  | .tc _ t, h, h' => (Principal.unk_info (t := t) (κ := .ty) h h').1
  | .mod _ _, h, h' => (List.mem_append.mp h').elim (fun h' => (Principal.unk_info h.1 h').1) fun h' => unk_info h.2 h'
  | .fct _ _ Γ, h, h' => unk_info (d := Γ) h.2 h'
  | .poly _ _ _, h, h' => (List.mem_append.mp h').elim (unk_info h.1) (unk_info h.2)
  | .nil, _, h' | .tail _, _, h' => by simp [unks] at h'
  | .bind _ _, h, h' => (List.mem_append.mp h').elim (unk_info h.1) (unk_info h.2)
  | .field _ _ _, h, h' => (List.mem_append.mp h').elim (unk_info h.2.1) (unk_info h.2.2)

theorem PW.shrink {U U' : Unks} {K K' : List Kind} (hK : K' <+: K) : ∀ {d : Den}, d.PW U K → d.belowB K'.length = true →
    (∀ k ∈ d.unks, (U' k).1 <+: K' ∧ (U k).2.Le (U' k).2) → d.PW U' K'
  | .sm t, h, hb, hu => PWF.shrink (t := t) (κ := .ty) hK h hb hu
  | .tc _ t, h, hb, hu => PWF.shrink (t := t) (κ := .ty) hK h hb hu
  | .mod _ _, h, hb, hu => by
    simp only [belowB, Bool.and_eq_true] at hb
    exact ⟨h.1.shrink hK hb.1 fun k hk => hu k (List.mem_append_left _ hk), h.2.shrink hK hb.2 fun k hk => hu k (List.mem_append_right _ hk)⟩
  | .fct _ _ Γ, h, hb, hu => ⟨h.1, PW.shrink (d := Γ) hK h.2 hb hu⟩
  | .poly _ _ _, h, hb, hu => by
    simp only [belowB, Bool.and_eq_true] at hb
    exact ⟨h.1.shrink hK hb.1 fun k hk => hu k (List.mem_append_left _ hk), h.2.shrink hK hb.2 fun k hk => hu k (List.mem_append_right _ hk)⟩
  | .nil, _, _, _ | .tail _, _, _, _ => trivial
  | .bind _ _, h, hb, hu => by
    simp only [belowB, Bool.and_eq_true] at hb
    exact ⟨h.1.shrink hK hb.1 fun k hk => hu k (List.mem_append_left _ hk), h.2.shrink hK hb.2 fun k hk => hu k (List.mem_append_right _ hk)⟩
  | .field _ _ _, h, hb, hu => by
    simp only [belowB, Bool.and_eq_true] at hb
    exact ⟨h.1, h.2.1.shrink hK hb.1 fun k hk => hu k (List.mem_append_left _ hk), h.2.2.shrink hK hb.2 fun k hk => hu k (List.mem_append_right _ hk)⟩

end Den

/-! ## Out of scope -/

/-- `d` must be in scope `K`, a part of its scope `K'`. -/
def down {n : Nat} {U : Unks} {K K' : List Kind} (d : Den) (hK : K <+: K') (hd : d.PW U K') (hl : d.Low n) :
    Ans n U (fun U _ g => g.PW U K) fun θ g => g = d.fillIn θ ∧ g.WF K :=
  if hb : d.belowB K.length = true then
    let U' : Unks := fun k => if k ∈ d.unks then (shorter (U k).1 K, (U k).2) else U k
    have hin : ∀ k ∈ d.unks, U' k = (shorter (U k).1 K, (U k).2) := fun k hk => by simp [U', hk]
    have hout : ∀ k, k ∉ d.unks → U' k = U k := fun k hk => by simp [U', hk]
    have hp : d.PW U' K := hd.shrink hK hb fun k hk => by rw [hin k hk]; exact ⟨shorter_right (Den.unk_info hd hk) hK, Le_refl _⟩
    .ok n U' .unk d ⟨Nat.le_refl _, fun i hi => ⟨by
        by_cases h : i ∈ d.unks
        · refine ⟨?_, ?_⟩ <;> rw [hin i h]
          · exact shorter_left (Den.unk_info hd h) hK
          · exact Le_refl _
        · refine ⟨?_, ?_⟩ <;> rw [hout i h]
          · exact List.prefix_refl _
          · exact Le_refl _, fun k hk => by rw [List.mem_singleton.mp hk]; exact hi⟩, hp, hl,
      fun θ θ' _ h' he => ⟨Den.fill_low (fun i hi => (he i hi).symm) hl, Den.fill_WF h' hp⟩,
      fun θ g hθ ⟨hg, hw⟩ => ⟨θ, fun k => by
        by_cases h : k ∈ d.unks
        · rw [hin k h]
          exact WF_shorter (hθ k) ((Den.below_of_fill (d := d) (by rw [← hg]; exact Den.cs_of_WF hw)).2 k h) (shorter_left (Den.unk_info hd h) hK)
        · rw [hout k h]; exact hθ k, fun _ _ => rfl, hg⟩⟩
  else .no fun θ g _ ⟨hg, hw⟩ => hb (Den.below_of_fill (d := d) (by rw [← hg]; exact Den.cs_of_WF hw)).1

/-! ## Steps, written with what to do next

All may give up. The question of the next step refers to the unknowns before the step, through `after`. -/

abbrev Ask (n : Nat) (U : Unks) (O : Shape) (P : (Nat → Ty) → Den → Prop) := Option (Ans n U O P)

/-- The type in a pattern that is a type -/
def Den.ty : Den → Ty
  | .sm t => t
  | .tc _ t => t
  | _ => .nil

section
variable {n : Nat} {U : Unks} {O : Shape}

def Ask.congr {P Q : (Nat → Ty) → Den → Prop} (h : ∀ θ d, Sol U θ → (P θ d ↔ Q θ d)) (a : Ask n U O P) : Ask n U O Q := a.map (Ans.congr h)

def Ask.no {P : (Nat → Ty) → Den → Prop} (h : ∀ θ d, Sol U θ → ¬ P θ d) : Ask n U O P := some (.no h)

/-- Something known -/
def Ask.pure {P : (Nat → Ty) → Den → Prop} (d : Den) (hd : O U n d) (hl : d.Low n) (h : ∀ θ g, Sol U θ → (P θ g ↔ g = d.fillIn θ)) : Ask n U O P :=
  some (.congr (fun θ g hθ => (h θ g hθ).symm) (.pure d hd hl))

theorem IsAns.isSub {P : (Nat → Ty) → Den → Prop} {n' : Nat} {U' : Unks} {S : Nat → Ty} {ts : Den} (h : IsAns n U O P n' U' S ts) : IsSub n U n' U' S := h.sub

/-- After an answer -/
def Ask.after {O₀ : Shape} {P : (Nat → Ty) → Den → Prop} {P₂ : (Nat → Ty) → Den → Den → Prop} (hl : ∀ g, Local n fun θ => P₂ θ g) (a : Ans n U O₀ P)
    (k : ∀ n' U' S d, n ≤ n' → IsSub n U n' U' S → O₀ U' n' d → d.Low n' → Ask n' U' O fun θ' => P₂ (Principal.after n U S θ') (d.fillIn θ')) :
    Ask n U O fun θ g => ∃ d, P θ d ∧ P₂ θ d g :=
  a.bindO hl fun n' U' S d h => k n' U' S d h.le h.sub h.out h.low

/-- A new unknown -/
def Ask.fresh {P₂ : (Nat → Ty) → Ty → Den → Prop} (K : List Kind) (κ : Kind) (hl : ∀ t, Local n fun θ => P₂ θ t)
    (k : ∀ n' U' S t, n ≤ n' → IsSub n U n' U' S → PWF U' K t κ → (∀ i ∈ t.unks, i < n') → Ask n' U' O fun θ' => P₂ (Principal.after n U S θ') (t.fillIn θ')) :
    Ask n U O fun θ g => ∃ t : Ty, t.WF K κ ∧ P₂ θ t g :=
  .congr (P := fun θ g => ∃ d : Den, (∃ t : Ty, d = .sm t ∧ t.WF K κ) ∧ P₂ θ d.ty g) (fun _ _ _ => ⟨fun ⟨_, ⟨t, e, h⟩, h'⟩ => ⟨t, h, by rw [e] at h'; exact h'⟩, fun ⟨t, h, h'⟩ => ⟨_, ⟨t, rfl, h⟩, h'⟩⟩) <|
    .after (P₂ := fun θ d g => P₂ θ d.ty g) (fun d => hl d.ty) (.fresh K κ) fun n' U' S d hn hS hd hlow =>
      have e : d = Den.sm d.ty ∧ PWF U' K d.ty κ := by obtain ⟨t, rfl, h⟩ := hd; exact ⟨rfl, h⟩
      (k n' U' S d.ty hn hS e.2 (by rw [e.1] at hlow; exact hlow)).congr fun θ g _ => by rw [show (d.fillIn θ).ty = d.ty.fillIn θ by rw [e.1]; rfl]

/-- `t` should have the shape `f a b`. -/
def Ask.expect {P₂ : (Nat → Ty) → Ty → Ty → Den → Prop} (K K' : List Kind) (κ κ₁ κ₂ : Kind) [κ.NotCon] (t : Ty) (f g : Ty → Ty → Ty) (ht : PWF U K' t κ) (hlt : ∀ i ∈ t.unks, i < n)
    (hf : ∀ U a b, PWF U K a κ₁ → PWF U K b κ₂ → PWF U K' (f a b) κ) (hu : ∀ a b i, i ∈ (f a b).unks → i ∈ a.unks ∨ i ∈ b.unks)
    (hg : ∀ a b θ, (f a b).fillIn θ = g (a.fillIn θ) (b.fillIn θ)) (hl : ∀ a b, Local n fun θ => P₂ θ a b)
    (k : ∀ n' U' S a b, n ≤ n' → IsSub n U n' U' S → PWF U' K a κ₁ → PWF U' K b κ₂ → (∀ i ∈ a.unks, i < n') → (∀ i ∈ b.unks, i < n') →
      Ask n' U' O fun θ' => P₂ (Principal.after n U S θ') (a.fillIn θ') (b.fillIn θ')) :
    Ask n U O fun θ d => ∃ a b, a.WF K κ₁ ∧ b.WF K κ₂ ∧ t.fillIn θ = g a b ∧ P₂ θ a b d :=
  let fst : Den → Ty := fun d => match d with | .bind a _ => a.ty | _ => .nil
  let snd : Den → Ty := fun d => match d with | .bind _ b => b.ty | _ => .nil
  .congr (P := fun θ d => ∃ d₀, (∃ a b, d₀ = .bind (.sm a) (.sm b) ∧ a.WF K κ₁ ∧ b.WF K κ₂ ∧ t.fillIn θ = g a b) ∧ P₂ θ (fst d₀) (snd d₀) d)
    (fun θ d _ => ⟨fun ⟨_, ⟨a, b, e, h₁, h₂, h₃⟩, h₄⟩ => ⟨a, b, h₁, h₂, h₃, by rw [e] at h₄; exact h₄⟩, fun ⟨a, b, h₁, h₂, h₃, h₄⟩ => ⟨_, ⟨a, b, rfl, h₁, h₂, h₃⟩, h₄⟩⟩) <|
  .after (P₂ := fun θ d₀ d => P₂ θ (fst d₀) (snd d₀) d) (fun d₀ => hl _ _) (Principal.expect K K' κ κ₁ κ₂ t f g ht hlt hf hu hg) fun n' U' S d hn hS hd hlow =>
    have e : d = .bind (.sm (fst d)) (.sm (snd d)) ∧ PWF U' K (fst d) κ₁ ∧ PWF U' K (snd d) κ₂ := by obtain ⟨a, b, rfl, h₁, h₂⟩ := hd; exact ⟨rfl, h₁, h₂⟩
    have hlow' : (Den.bind (.sm (fst d)) (.sm (snd d))).Low n' := by rw [← e.1]; exact hlow
    (k n' U' S (fst d) (snd d) hn hS e.2.1 e.2.2 hlow'.1 hlow'.2).congr fun θ g _ => by
      rw [show fst (d.fillIn θ) = (fst d).fillIn θ by rw [e.1]; rfl, show snd (d.fillIn θ) = (snd d).fillIn θ by rw [e.1]; rfl]

/-- `d` must be in scope `K`. -/
def Ask.down {P₂ : (Nat → Ty) → Den → Den → Prop} {K K' : List Kind} (d : Den) (hK : K <+: K') (hd : d.PW U K') (hld : d.Low n) (hl : ∀ d, Local n fun θ => P₂ θ d)
    (k : ∀ n' U' S d', n ≤ n' → IsSub n U n' U' S → Den.PW U' K d' → d'.Low n' → Ask n' U' O fun θ' => P₂ (Principal.after n U S θ') (d'.fillIn θ')) :
    Ask n U O fun θ g => (d.fillIn θ).WF K ∧ P₂ θ (d.fillIn θ) g :=
  .congr (P := fun θ g => ∃ d₀, (d₀ = d.fillIn θ ∧ d₀.WF K) ∧ P₂ θ d₀ g) (fun θ g _ => ⟨fun ⟨_, ⟨e, h₁⟩, h₂⟩ => by rw [← e]; exact ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨_, ⟨rfl, h₁⟩, h₂⟩⟩) <|
    .after hl (Principal.down d hK hd hld) fun n' U' S d' hn hS hd' hlow => k n' U' S d' hn hS hd' hlow

end

/-! ## Applying type constructors that may mention unknowns -/

theorem nth_unks {i : Nat} : ∀ {m j : Nat} {a : Ty}, i ∈ (a.nth m j).unks → i ∈ a.unks
  | 0, _, _, h => by rwa [nth_zero] at h
  | _ + 1, 0, .arr _ _, h => List.mem_append_left _ h
  | _ + 1, _ + 1, .arr _ b, h => List.mem_append_right _ (nth_unks (a := b) h)
  | _ + 1, _, .int, h | _ + 1, _, .bool, h | _ + 1, _, .con _, h | _ + 1, _, .unk _, h | _ + 1, _, .typ _, h | _ + 1, _, .rcd _, h | _ + 1, _, .nil, h | _ + 1, _, .cons _ _ _, h
  | _ + 1, _, .app _ _, h | _ + 1, _, .lam _ _, h | _ + 1, _, .bv _ _, h => h

theorem nth_PWF {U : Unks} {K : List Kind} {o : Option Nat} : ∀ {m i : Nat} {a : Ty}, PWF U K a .ty o → a.Shape m → PWF U K (a.nth m i) .ty o
  | 0, _, a, h, _ => by rw [nth_zero]; exact h
  | _ + 1, 0, .arr _ _, h, _ => h.1
  | _ + 1, _ + 1, .arr _ b, h, h' => nth_PWF (a := b) h.2 h'

theorem inst_unks {a : Ty} {i : Nat} : ∀ {b : Ty}, i ∈ (b.inst a).unks → i ∈ b.unks ∨ i ∈ a.unks
  | .arr _ _, h | .cons _ _ _, h => (List.mem_append.mp h).elim (fun h => (inst_unks h).imp (List.mem_append_left _) id) fun h => (inst_unks h).imp (List.mem_append_right _) id
  | .typ b, h | .rcd b, h | .app _ b, h => inst_unks (b := b) h
  | .bv _ _, h => .inr (nth_unks h)
  | .int, h | .bool, h | .con _, h | .unk _, h | .nil, h | .lam _ _, h => .inl h

theorem appTy_unks {c a : Ty} {i : Nat} (h : i ∈ (appTy c a).unks) : i ∈ c.unks ∨ i ∈ a.unks := by
  cases c with
  | lam _ b => exact inst_unks (b := b) h
  | con _ => exact .inr h
  | _ => simp [appTy, Ty.unks] at h

theorem PWF_inst {U : Unks} {K : List Kind} {o : Option Nat} {m : Nat} {a : Ty} (ha : PWF U K a .ty o) (hs : a.Shape m) : ∀ {b : Ty} {κ : Kind}, PWF U K b κ (some m) → PWF U K (b.inst a) κ o
  | .int, .ty, _ | .bool, .ty, _ | .nil, .row _, _ => trivial
  | .con _, .ty, h | .con _, .row _, h | .con _, .con _, h | .unk _, .ty, h | .unk _, .row _, h | .unk _, .con _, h | .lam _ _, .con _, h => h
  | .arr _ _, .ty, h => ⟨PWF_inst ha hs h.1, PWF_inst ha hs h.2⟩
  | .typ b, .ty, h => PWF_inst ha hs (b := b) (κ := .ty) h
  | .rcd b, .ty, h => PWF_inst ha hs (b := b) (κ := .row []) h
  | .cons _ _ _, .row _, h => ⟨h.1, PWF_inst ha hs h.2.1, PWF_inst ha hs h.2.2⟩
  | .app _ _, .ty, h => ⟨h.1.imp (fun _ h => h) fun _ => shape_inst a, PWF_inst ha hs h.2⟩
  | .bv _ _, .ty, h => by obtain ⟨h, _⟩ := h; cases h; exact nth_PWF ha hs

theorem PWF_appTy {U : Unks} {K : List Kind} {o : Option Nat} {m : Nat} {c a : Ty} (hc : PWF U K c (.con m)) (hn : ∀ i, c ≠ .unk i) (ha : PWF U K a .ty o) (hs : a.Shape m) : PWF U K (appTy c a) .ty o := by
  cases c with
  | con _ => exact ⟨⟨m, hc, hs⟩, ha⟩
  | lam m' b => obtain ⟨rfl, hc⟩ := hc; exact PWF_inst ha hs (b := b) hc
  | unk i => exact absurd rfl (hn i)
  | _ => exact hc.elim

theorem fill_inst {U : Unks} {K : List Kind} {θ : Nat → Ty} (hθ : Sol U θ) {m : Nat} {a : Ty} (hs : a.Shape m) : ∀ {b : Ty} {κ : Kind}, PWF U K b κ (some m) → (b.inst a).fillIn θ = (b.fillIn θ).inst (a.fillIn θ)
  | .int, _, _ | .bool, _, _ | .nil, _, _ | .con _, _, _ | .lam _ _, _, _ => rfl
  | .bv _ _, .ty, h => by obtain ⟨h, _⟩ := h; cases h; exact nth_fillIn θ hs
  | .unk i, _, _ => (inst_closed (hθ i)).symm
  | .arr _ _, .ty, h => by simp only [inst, fillIn, fill_inst hθ hs h.1, fill_inst hθ hs h.2]
  | .typ b, .ty, h => by simp only [inst, fillIn, fill_inst hθ hs (b := b) (κ := .ty) h]
  | .rcd b, .ty, h => by simp only [inst, fillIn, fill_inst hθ hs (b := b) (κ := .row []) h]
  | .app _ _, .ty, h => by simp only [inst, fillIn, fill_inst hθ hs h.2]
  | .cons l b r, .row _, h => by simp only [inst, fillIn]; rw [inst_insert (fillIn_WF hθ h.2.2), fill_inst hθ hs h.2.1, fill_inst hθ hs h.2.2]

theorem fill_appTy {U : Unks} {K : List Kind} {θ : Nat → Ty} (hθ : Sol U θ) {m : Nat} {c : Ty} (hc : PWF U K c (.con m)) (hn : ∀ i, c ≠ .unk i) {a : Ty} (hs : a.Shape m) :
    (appTy c a).fillIn θ = appTy (c.fillIn θ) (a.fillIn θ) := by
  cases c with
  | con _ => rfl
  | lam m' b => obtain ⟨rfl, hc⟩ := hc; exact fill_inst hθ hs (b := b) hc
  | unk i => exact absurd rfl (hn i)
  | _ => exact hc.elim

/-- If a type is a list of arguments when its unknowns are no functions, it is one. -/
theorem shape_of_fill {θ : Nat → Ty} (hθ : ∀ i a b, θ i ≠ .arr a b) : ∀ {m : Nat} {t : Ty}, (t.fillIn θ).Shape m → t.Shape m
  | 0, _, _ => trivial
  | _ + 1, .arr _ b, h => shape_of_fill hθ (t := b) h
  | _ + 1, .unk i, h => by
    simp only [fillIn] at h
    cases e : θ i <;> rw [e] at h <;> first | exact absurd e (hθ i _ _) | exact h.elim
  | _ + 1, .cons l a r, h => by
    have := look_insert_isSome l (a.fillIn θ) (r.fillIn θ)
    simp only [fillIn] at h
    generalize (r.fillIn θ).insert l (a.fillIn θ) = z at h this
    cases z <;> first | (simp [look] at this; done) | exact h
  | _ + 1, .int, h | _ + 1, .bool, h | _ + 1, .con _, h | _ + 1, .typ _, h | _ + 1, .rcd _, h | _ + 1, .nil, h | _ + 1, .app _ _, h | _ + 1, .lam _ _, h | _ + 1, .bv _ _, h => h

theorem PWF.tighten {U : Unks} {K : List Kind} {o : Option Nat} : ∀ {t : Ty} {κ : Kind}, PWF U K t κ o → ¬ t.Uses → PWF U K t κ
  | .int, .ty, _, _ | .bool, .ty, _, _ | .nil, .row _, _, _ => trivial
  | .con _, .ty, h, _ | .con _, .row _, h, _ | .con _, .con _, h, _ | .unk _, .ty, h, _ | .unk _, .row _, h, _ | .unk _, .con _, h, _ | .lam _ _, .con _, h, _ => h
  | .arr _ _, .ty, h, h' => ⟨h.1.tighten fun h => h' (.inl h), h.2.tighten fun h => h' (.inr h)⟩
  | .typ a, .ty, h, h' => PWF.tighten (t := a) (κ := .ty) h h'
  | .rcd a, .ty, h, h' => PWF.tighten (t := a) (κ := .row []) h h'
  | .cons _ _ _, .row _, h, h' => ⟨h.1, h.2.1.tighten fun h => h' (.inl h), h.2.2.tighten fun h => h' (.inr h)⟩
  | .app _ _, .ty, h, h' => ⟨h.1, h.2.tighten h'⟩
  | .bv _ _, .ty, _, h => absurd trivial h

theorem uses_insert {l : String} {a : Ty} : ∀ {r : Ty}, a.Uses ∨ r.Uses → (r.insert l a).Uses := by
  intro r
  induction r with
  | cons m c r _ ih => intro h; by_cases h' : l < m <;> simp only [Ty.insert, h', ite_true, ite_false, Ty.Uses] at h ⊢ <;> grind
  | _ => intro h; exact h

theorem uses_fill (θ : Nat → Ty) : ∀ {t : Ty}, t.Uses → (t.fillIn θ).Uses
  | .bv _ _, _ => trivial
  | .arr _ _, h => h.imp (uses_fill θ) (uses_fill θ)
  | .cons _ _ _, h => uses_insert (h.imp (uses_fill θ) (uses_fill θ))
  | .typ a, h | .rcd a, h | .app _ a, h => uses_fill θ (t := a) h

theorem appTy_ty {N : List Kind} {m : Nat} {c a : Ty} {k : Kind} {o : Option Nat} (hc : c.WF N (.con m)) (ha : a.WF N .ty o) (hs : a.Shape m) (h : (appTy c a).WF N k o) : k = .ty := by
  have h₀ := appTy_WF hc ha hs
  cases k with
  | ty => rfl
  | row _ => exact (not_both₂ h₀ h).elim
  | con m' => generalize appTy c a = t at h₀ h; cases t <;> first | exact h₀.elim | exact h.elim | (exact absurd (h₀.symm.trans h) (by simp))

/-! ## Written types -/

abbrev TyShape (K : List Kind) (κ : Kind) (o : Option Nat := none) : Shape := fun U _ d => ∃ t, d = .sm t ∧ PWF U K t κ o

/-- An answer that is a type in scope `K`, of kind `κ`, with `Q` about its meaning -/
abbrev AskT (n : Nat) (U : Unks) (K : List Kind) (κ : Kind) (Q : (Nat → Ty) → Ty → Prop) (o : Option Nat := none) := Ask n U (TyShape K κ o) fun θ d => ∃ t, d = .sm t ∧ t.WF K κ o ∧ Q θ t

section
variable {n : Nat} {U : Unks} {K : List Kind} {κ : Kind} {o : Option Nat}

def AskT.known {Q : (Nat → Ty) → Ty → Prop} (t : Ty) (ht : PWF U K t κ o) (hl : ∀ i ∈ t.unks, i < n) (h : ∀ θ, Sol U θ → ∀ t', t'.WF K κ o → (Q θ t' ↔ t' = t.fillIn θ)) :
    AskT n U K κ Q o :=
  .pure (.sm t) ⟨t, rfl, ht⟩ hl fun θ d hθ => ⟨fun ⟨t', e, hw, hq⟩ => by rw [e, (h θ hθ t' hw).mp hq]; rfl, fun e => ⟨_, e, fillIn_WF hθ ht, (h θ hθ _ (fillIn_WF hθ ht)).mpr rfl⟩⟩

def AskT.no {Q : (Nat → Ty) → Ty → Prop} (h : ∀ θ, Sol U θ → ∀ t', t'.WF K κ o → ¬ Q θ t') : AskT n U K κ Q o := Ask.no fun θ _ hθ ⟨t', _, hw, hq⟩ => h θ hθ t' hw hq

theorem rcd_local {t : Ty} (hl : ∀ i ∈ t.unks, i < n) {P : Ty → Den → Prop} : Local n fun θ => P (t.fillIn θ) := fun θ θ₂ g h h' => by
  show P (t.fillIn θ₂) g; rw [← fill_low hl h]; exact h'

/-- Follow a path to a type field. -/
def follow_ask {n : Nat} {U : Unks} {K : List Kind} : (ls : List String) → (u : Ty) → PWF U K u .ty → (∀ i ∈ u.unks, i < n) →
    AskT n U K .ty fun θ t => (u.fillIn θ).follow ls = some (.typ t)
  | [], u, hu, hl =>
    Ask.congr (P := fun θ d => ∃ a b : Ty, a.WF K .ty ∧ b.WF K .ty ∧ u.fillIn θ = .typ a ∧ d = .sm a)
      (fun θ d _ => ⟨fun ⟨a, _, ha, _, h, e⟩ => ⟨a, e, ha, by simp [follow, h]⟩, fun ⟨t, e, ht, h⟩ => ⟨t, .int, ht, trivial, by simpa [follow] using h, e⟩⟩) <|
    .expect (P₂ := fun _ a _ d => d = .sm a) K K .ty .ty .ty u (fun a _ => .typ a) (fun a _ => .typ a) hu hl (fun _ _ _ h _ => h) (fun _ _ _ h => .inl h) (fun _ _ _ => rfl)
      (fun _ _ _ _ _ _ h => h) fun n' U' S a b hn hS ha hb hla hlb => .pure (.sm a) ⟨a, rfl, ha⟩ hla fun _ _ _ => Iff.rfl
  | l :: ls, u, hu, hl =>
    Ask.congr (P := fun θ d => ∃ a r : Ty, a.WF K .ty ∧ r.WF K (.row [l]) ∧ u.fillIn θ = .rcd (r.insert l a) ∧ ∃ t, d = .sm t ∧ t.WF K .ty ∧ a.follow ls = some (.typ t))
      (fun θ d hθ => ⟨fun ⟨a, r, ha, hr, h, t, e, ht, hf⟩ => ⟨t, e, ht, by simp only [follow, h, look_insert (look_of_WF hr List.mem_cons_self), Option.bind_some]; exact hf⟩,
        fun ⟨t, e, ht, h⟩ => by
          have hw := fillIn_WF hθ hu
          simp only at h ⊢
          cases hu' : u.fillIn θ with
          | rcd r =>
            rw [hu'] at h hw
            simp only [follow, Option.bind_eq_some_iff] at h
            obtain ⟨a, h₁, h₂⟩ := h
            have := WF_look (ls := []) hw h₁
            exact ⟨a, r.without [l], this.2.1, this.2.2, by rw [insert_look_without (ls := []) hw h₁], t, e, ht, h₂⟩
          | _ => rw [hu'] at h; simp [follow] at h⟩) <|
    .expect (P₂ := fun _ a _ d => ∃ t : Ty, d = .sm t ∧ t.WF K .ty ∧ a.follow ls = some (.typ t)) K K .ty .ty (.row [l]) u (fun a r => .rcd (.cons l a r)) (fun a r => .rcd (r.insert l a)) hu hl
      (fun _ _ _ ha hr => ⟨by simp, ha, hr⟩) (fun _ _ _ h => List.mem_append.mp h) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ h => h)
      fun n' U' S a r hn hS ha hr hla hlr => follow_ask ls a ha hla

end

/-! ## Environments -/

theorem get_fill (θ : Nat → Ty) : ∀ (Γ : Den) (x : Nat), (Γ.fillIn θ).get x = (Γ.get x).map (Den.fillIn θ)
  | .bind _ _, 0 => rfl
  | .bind _ Γ, x + 1 => get_fill θ Γ x
  | .sm _, _ | .tc _ _, _ | .mod _ _, _ | .fct _ _ _, _ | .poly _ _ _, _ | .nil, _ | .tail _, _ | .field _ _ _, _ => by simp [Den.fillIn, Den.get]

theorem view_fill (θ : Nat → Ty) : ∀ d : Den, (d.fillIn θ).view = d.view.map (fillIn θ)
  | .poly _ _ a => by cases a <;> rfl
  | .sm _ | .tc _ _ | .mod _ _ | .fct _ _ _ | .nil | .tail _ | .bind _ _ | .field _ _ _ => rfl

theorem get_PW {U : Unks} {K : List Kind} {E : Den} : ∀ {Γ : Den} {x : Nat}, Γ.PW U K → Γ.get x = some E → E.PW U K
  | .bind _ _, 0, h, h' => by cases h'; exact h.1
  | .bind _ Γ, x + 1, h, h' => get_PW (Γ := Γ) (x := x) h.2 h'
  | .sm _, _, _, h | .tc _ _, _, _, h | .mod _ _, _, _, h | .fct _ _ _, _, _, h | .poly _ _ _, _, _, h | .nil, _, _, h | .tail _, _, _, h | .field _ _ _, _, _, h => by cases h

theorem get_low {n : Nat} {E : Den} : ∀ {Γ : Den} {x : Nat}, Γ.Low n → Γ.get x = some E → E.Low n
  | .bind _ _, 0, h, h' => by cases h'; exact h.1
  | .bind _ Γ, x + 1, h, h' => get_low (Γ := Γ) (x := x) h.2 h'
  | .sm _, _, _, h | .tc _ _, _, _, h | .mod _ _, _, _, h | .fct _ _ _, _, _, h | .poly _ _ _, _, _, h | .nil, _, _, h | .tail _, _, _, h | .field _ _ _, _, _, h => by cases h

theorem small_PW {U : Unks} {K : List Kind} {n : Nat} {d : Den} {t : Ty} (h : d.PW U K) (hl : d.Low n) (h' : d.small = some t) : PWF U K t .ty ∧ ∀ i ∈ t.unks, i < n := by
  cases d with
  | sm _ => cases h'; exact ⟨h, hl⟩
  | mod _ _ => cases h'; exact ⟨h.1.mono_row (by simp), hl.1⟩
  | _ => cases h'

theorem view_PW {U : Unks} {K : List Kind} {n : Nat} {d : Den} {t : Ty} (h : d.PW U K) (hl : d.Low n) (h' : d.view = some t) : PWF U K t .ty ∧ ∀ i ∈ t.unks, i < n := by
  cases d with
  | poly _ _ a => exact small_PW (d := a) h.2 hl.2 h'
  | sm t => exact small_PW (d := .sm t) h hl h'
  | mod r b => exact small_PW (d := .mod r b) h hl h'
  | _ => cases h'

theorem look_fillD (θ : Nat → Ty) (l : String) : ∀ b : Den, (b.fillIn θ).look l = (b.look l).map (Den.fillIn θ)
  | .field l' d b => by by_cases e : l = l' <;> simp [Den.fillIn, Den.look, e, look_fillD θ l b]
  | .sm _ | .tc _ _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .tail _ | .bind _ _ => rfl

theorem look_PWD {U : Unks} {K : List Kind} {l : String} {d' : Den} : ∀ {d : Den}, d.PW U K → d.look l = some d' → d'.PW U K
  | .field l' d b, h, h' => by
    by_cases e : l = l'
    · simp only [Den.look, e, ite_true, Option.some.injEq] at h'; exact h' ▸ h.2.1
    · simp only [Den.look, e, ite_false] at h'; exact look_PWD h.2.2 h'
  | .sm _, _, h | .tc _ _, _, h | .mod _ _, _, h | .fct _ _ _, _, h | .poly _ _ _, _, h | .nil, _, h | .tail _, _, h | .bind _ _, _, h => by cases h

theorem look_lowD {n : Nat} {l : String} {d' : Den} : ∀ {d : Den}, d.Low n → d.look l = some d' → d'.Low n
  | .field l' d b, h, h' => by
    by_cases e : l = l'
    · simp only [Den.look, e, ite_true, Option.some.injEq] at h'; exact h' ▸ h.1
    · simp only [Den.look, e, ite_false] at h'; exact look_lowD h.2 h'
  | .sm _, _, h | .tc _ _, _, h | .mod _ _, _, h | .fct _ _ _, _, h | .poly _ _ _, _, h | .nil, _, h | .tail _, _, h | .bind _ _, _, h => by cases h

theorem conAt_fill (θ : Nat → Ty) : ∀ (ls : List String) (d : Den), (d.fillIn θ).conAt ls = (d.conAt ls).map (fillIn θ)
  | [], d => by cases d <;> rfl
  | l :: ls, d => by
    cases d with
    | mod r b =>
      show ((b.fillIn θ).look l).bind _ = ((b.look l).bind _).map _
      rw [look_fillD]
      cases b.look l with
      | none => rfl
      | some g => exact conAt_fill θ ls g
    | _ => rfl

theorem conV_fill (θ : Nat → Ty) (ls : List String) (d : Den) : (d.fillIn θ).conV ls = (d.conV ls).map (fillIn θ) := by
  cases d with
  | poly _ _ a => exact conAt_fill θ ls a
  | sm t => exact conAt_fill θ ls (.sm t)
  | tc m t => exact conAt_fill θ ls (.tc m t)
  | mod r b => exact conAt_fill θ ls (.mod r b)
  | fct g e Γ => exact conAt_fill θ ls (.fct g e Γ)
  | nil => exact conAt_fill θ ls .nil
  | tail k => exact conAt_fill θ ls (.tail k)
  | bind d Γ => exact conAt_fill θ ls (.bind d Γ)
  | field l d b => exact conAt_fill θ ls (.field l d b)

/-- A known constructor, taken apart -/
def Ty.lamN : Ty → Nat | .lam m _ => m | _ => 0
def Ty.lamB : Ty → Ty | .lam _ b => b | t => t

theorem conAt_PW {U : Unks} {K : List Kind} {n : Nat} {b : Ty} : ∀ (ls : List String) {d : Den}, d.PW U K → d.Low n → d.conAt ls = some b → b = .lam b.lamN b.lamB ∧ PWF U K b.lamB .ty (some b.lamN) ∧ ∀ i ∈ b.lamB.unks, i < n
  | [], d, h, hl, h' => by cases d <;> first | (cases h'; exact ⟨rfl, h, hl⟩) | cases h'
  | l :: ls, d, h, hl, h' => by
    cases d with
    | mod r big => obtain ⟨g, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h'; exact conAt_PW ls (look_PWD h.2 h₁) (look_lowD hl.2 h₁) h₂
    | _ => cases h'

theorem conV_PW {U : Unks} {K : List Kind} {n : Nat} {b : Ty} {ls : List String} {d : Den} (h : d.PW U K) (hl : d.Low n) (h' : d.conV ls = some b) :
    b = .lam b.lamN b.lamB ∧ PWF U K b.lamB .ty (some b.lamN) ∧ ∀ i ∈ b.lamB.unks, i < n := by
  cases d with
  | poly _ _ a => exact conAt_PW ls (d := a) h.2 hl.2 h'
  | sm t => exact conAt_PW ls (d := .sm t) h hl h'
  | tc m t => exact conAt_PW ls (d := .tc m t) h hl h'
  | mod r b => exact conAt_PW ls (d := .mod r b) h hl h'
  | fct s e Γ => exact conAt_PW ls (d := .fct s e Γ) h hl h'
  | nil => exact conAt_PW ls (d := .nil) h hl h'
  | tail k => exact conAt_PW ls (d := .tail k) h hl h'
  | bind d Γ => exact conAt_PW ls (d := .bind d Γ) h hl h'
  | field l d b => exact conAt_PW ls (d := .field l d b) h hl h'

theorem env_con {Γ : Den} {x : Nat} {ls : List String} {b : Ty} : (∃ S C, (envOf Γ)[x]? = some (.val S C) ∧ C ls b) ↔ (Γ.get x).bind (Den.conV ls) = some b := by
  constructor
  · rintro ⟨S, C, h, h'⟩; exact envOf_con h h'
  · intro h
    induction Γ generalizing x with
    | bind d Γ _ ih =>
      cases x with
      | zero => exact ⟨_, _, rfl, h⟩
      | succ x => exact ih h
    | _ => simp [Den.get] at h

theorem env_iff {Γ : Den} {x : Nat} {K : List Kind} {u : Ty} : (∃ S C, (envOf Γ)[x]? = some (.val S C) ∧ S K u) ↔ (Γ.get x).bind Den.view = some u := by
  constructor
  · rintro ⟨S, C, h, h'⟩; exact envOf_get h h'
  · intro h
    induction Γ generalizing x with
    | bind d Γ _ ih =>
      cases x with
      | zero => exact ⟨_, _, rfl, h⟩
      | succ x => exact ih h
    | _ => simp [Den.get] at h

/-! ## What written types mean -/

def WTy.owns : WTy → List Nat
  | own i => [i]
  | arr a b => a.owns ++ b.owns
  | typ a => a.owns
  | rcd r => r.owns
  | cons _ a r => a.owns ++ r.owns
  | ownA i a => i :: a.owns
  | pathA _ _ a => a.owns
  | _ => []

theorem Is_own {K : List Kind} {Γ : Env} {own own' : Nat → Ty} : ∀ {w : WTy} {t : Ty} {N : List Kind} {p : Option Nat}, (∀ i ∈ w.owns, own i = own' i) → w.Is K Γ own t N p → w.Is K Γ own' t N p
  | .own i, _, _, _, h, h' => (show _ = _ from h').trans (h i (List.mem_singleton.mpr rfl))
  | .arr _ _, _, _, _, h, ⟨t₁, t₂, e, h₁, h₂⟩ => ⟨t₁, t₂, e, Is_own (fun i hi => h i (List.mem_append_left _ hi)) h₁, Is_own (fun i hi => h i (List.mem_append_right _ hi)) h₂⟩
  | .typ a, _, _, _, h, ⟨t₁, e, h₁⟩ => ⟨t₁, e, Is_own (w := a) h h₁⟩
  | .rcd a, _, _, _, h, ⟨t₁, e, h₁⟩ => ⟨t₁, e, Is_own (w := a) h h₁⟩
  | .cons _ _ _, _, _, _, h, ⟨t₁, t₂, e, h₁, h₂⟩ => ⟨t₁, t₂, e, Is_own (fun i hi => h i (List.mem_append_left _ hi)) h₁, Is_own (fun i hi => h i (List.mem_append_right _ hi)) h₂⟩
  | .ownA i _, _, _, _, h, ⟨u, e, hc, hw, h₁⟩ => ⟨u, by rw [← h i List.mem_cons_self]; exact e, by rw [← h i List.mem_cons_self]; exact hc, hw, Is_own (fun j hj => h j (List.mem_cons_of_mem _ hj)) h₁⟩
  | .pathA _ _ a, _, _, _, h, ⟨S, C, m, b, u, h₁, h₂, e, hs, hw, h₃⟩ => ⟨S, C, m, b, u, h₁, h₂, e, hs, hw, Is_own (w := a) h h₃⟩
  | .int, _, _, _, _, h | .bool, _, _, _, _, h | .nil, _, _, _, _, h | .same _ _, _, _, _, _, h | .path _ _, _, _, _, _, h | .bv _ _, _, _, _, _, h => h

/-- A well-kinded type with unknowns below `n`. A type constructor is always known, though it may mention unknowns. -/
structure Pat (n : Nat) (U : Unks) (K : List Kind) (t : Ty) (κ : Kind) : Prop where
  wf : PWF U K t κ
  low : ∀ i ∈ t.unks, i < n
  known : ¬ κ.NC → ∀ j, t ≠ .unk j

theorem Pat.of {n : Nat} {U : Unks} {K : List Kind} {t : Ty} {κ : Kind} [h : κ.NotCon] (h₁ : PWF U K t κ) (h₂ : ∀ i ∈ t.unks, i < n) : Pat n U K t κ := ⟨h₁, h₂, fun e => absurd h.ne e⟩

theorem fill_known {S : Nat → Ty} {t : Ty} (h : ∀ j, t ≠ .unk j) : ∀ j, t.fillIn S ≠ .unk j := fun j e => by
  cases t with
  | unk i => exact h i rfl
  | cons l a r => cases hr : r.fillIn S <;> simp only [fillIn, hr, Ty.insert] at e <;> first | cases e | (split at e <;> cases e)
  | _ => cases e

/-- Patterns for the abstract types and the rest of a signature, of kinds `ks`; `nil` beyond -/
def OwnOK (n : Nat) (U : Unks) (K ks : List Kind) (own : Nat → Ty) : Prop :=
  ∀ i, (∃ κ, ks[i]? = some κ ∧ Pat n U K (own i) κ) ∨ (ks[i]? = none ∧ own i = .nil)

theorem OwnOK.none {n : Nat} {U : Unks} {K : List Kind} : OwnOK n U K [] fun _ => .nil := fun _ => .inr ⟨rfl, rfl⟩

theorem OwnOK.sub {n n' : Nat} {U U' : Unks} {S : Nat → Ty} {K ks : List Kind} {own : Nat → Ty} (hS : IsSub n U n' U' S) (h : OwnOK n U K ks own) :
    OwnOK n' U' K ks fun i => (own i).fillIn S :=
  fun i => (h i).elim (fun ⟨κ, h₁, h⟩ => .inl ⟨κ, h₁, sub_PWF hS h.1 h.2, sub_low hS h.2, fun e => fill_known (h.3 e)⟩) fun ⟨h, e⟩ => .inr ⟨h, by show (own i).fillIn S = _; rw [e]; rfl⟩

theorem OwnOK.after {n n' : Nat} {U U' : Unks} {S : Nat → Ty} {K ks : List Kind} {own : Nat → Ty} (hS : IsSub n U n' U' S) (h : OwnOK n U K ks own) (θ' : Nat → Ty) :
    (fun i => ((own i).fillIn S).fillIn θ') = fun i => (own i).fillIn (Principal.after n U S θ') := funext fun i => by
  rcases h i with ⟨κ, _, h⟩ | ⟨_, e⟩
  · exact Ans.fill_after (n' := n') (fun i hi => (hS i hi).1) θ' h.1 h.2
  · rw [e]; rfl

theorem OwnOK.low {n : Nat} {U : Unks} {K ks : List Kind} {own : Nat → Ty} (h : OwnOK n U K ks own) {θ θ₂ : Nat → Ty} (he : ∀ i, i < n → θ i = θ₂ i) :
    (fun i => (own i).fillIn θ) = fun i => (own i).fillIn θ₂ := funext fun i => by
  rcases h i with ⟨κ, _, h⟩ | ⟨_, e⟩
  · exact fill_low h.2 he
  · rw [e]; rfl

/-- The meaning of `w` in the environment `Γ` -/
def Means (K : List Kind) (Γ : Den) (own : Nat → Ty) (w : WTy) (θ : Nat → Ty) (t : Ty) (N : List Kind := K) (p : Option Nat := none) : Prop :=
  w.Is K (envOf (Γ.fillIn θ)) (fun j => (own j).fillIn θ) t N p

theorem Means.after {n n' : Nat} {U U' : Unks} {S : Nat → Ty} {K K' ks : List Kind} {Γ : Den} {own : Nat → Ty} (hS : IsSub n U n' U' S) (hΓ : Γ.PW U K) (hΓl : Γ.Low n)
    (ho : OwnOK n U K' ks own) (w : WTy) (θ' : Nat → Ty) (t : Ty) {N : List Kind} {p : Option Nat} : Means K (Γ.fillIn S) (fun i => (own i).fillIn S) w θ' t N p ↔ Means K Γ own w (Principal.after n U S θ') t N p := by
  unfold Means; rw [Den.fill_after hS θ' hΓ hΓl, ho.after hS θ']

theorem Means.low {n : Nat} {U : Unks} {K K' ks : List Kind} {Γ : Den} {own : Nat → Ty} (hΓl : Γ.Low n) (ho : OwnOK n U K' ks own) {w : WTy} {θ θ₂ : Nat → Ty} {t : Ty} {N : List Kind} {p : Option Nat}
    (he : ∀ i, i < n → θ i = θ₂ i) (h : Means K Γ own w θ t N p) : Means K Γ own w θ₂ t N p := by
  unfold Means at *; rw [Den.fill_low he hΓl, ho.low he] at h; exact h

/-- A type, and what to do next -/
def AskT.next {n : Nat} {U : Unks} {K : List Kind} {κ : Kind} {O : Shape} {o : Option Nat} {Q : (Nat → Ty) → Ty → Prop} {P₂ : (Nat → Ty) → Ty → Den → Prop} (a : AskT n U K κ Q o) (hl : ∀ t, Local n fun θ => P₂ θ t)
    (k : ∀ n' U' S t, n ≤ n' → IsSub n U n' U' S → PWF U' K t κ o → (∀ i ∈ t.unks, i < n') → Ask n' U' O fun θ' => P₂ (Principal.after n U S θ') (t.fillIn θ')) :
    Ask n U O fun θ g => ∃ t : Ty, t.WF K κ o ∧ Q θ t ∧ P₂ θ t g :=
  Option.bind a fun a =>
    Ask.congr (P := fun θ g => ∃ d : Den, (∃ t : Ty, d = .sm t ∧ t.WF K κ o ∧ Q θ t) ∧ P₂ θ d.ty g)
      (fun _ _ _ => ⟨fun ⟨_, ⟨t, e, h, hq⟩, h'⟩ => ⟨t, h, hq, by rw [e] at h'; exact h'⟩, fun ⟨t, h, hq, h'⟩ => ⟨_, ⟨t, rfl, h, hq⟩, h'⟩⟩) <|
    .after (P₂ := fun θ d g => P₂ θ d.ty g) (fun d => hl d.ty) a fun n' U' S d hn hS hd hlow =>
      have e : d = Den.sm d.ty ∧ PWF U' K d.ty κ o := by obtain ⟨t, rfl, h⟩ := hd; exact ⟨rfl, h⟩
      (k n' U' S d.ty hn hS e.2 (by rw [e.1] at hlow; exact hlow)).congr fun θ g _ => by rw [show (d.fillIn θ).ty = d.ty.fillIn θ by rw [e.1]; rfl]

/-- The same for a type that is a list of `m + 1` arguments, by what is asked: then the pattern is one as well. -/
def AskT.nextS {n : Nat} {U : Unks} {K : List Kind} {κ : Kind} {O : Shape} {o : Option Nat} {Q : (Nat → Ty) → Ty → Prop} {P₂ : (Nat → Ty) → Ty → Den → Prop} (a : AskT n U K κ Q o) {m : Nat} (hs : ∀ θ t, Q θ t → t.Shape m)
    (hl : ∀ t, Local n fun θ => P₂ θ t) (k : ∀ n' U' S t, n ≤ n' → IsSub n U n' U' S → PWF U' K t κ o → (∀ i ∈ t.unks, i < n') → t.Shape m → Ask n' U' O fun θ' => P₂ (Principal.after n U S θ') (t.fillIn θ')) :
    Ask n U O fun θ g => ∃ t : Ty, t.WF K κ o ∧ Q θ t ∧ P₂ θ t g :=
  Option.bind a fun a =>
    let a' : Ans n U (fun U' n' d => TyShape K κ o U' n' d ∧ d.ty.Shape m) fun θ d => ∃ t, d = .sm t ∧ t.WF K κ o ∧ Q θ t := match a with
      | .no h => .no h
      | .ok n' U' S d h => .ok n' U' S d { h with out := ⟨h.out, by
          have h₁ : Sol U' fun i => (U' i).2.some := fun i => some_WF _ _
          obtain ⟨t, e, _, hq⟩ := h.sound _ _ (after_sol (n := n) (U := U) (fun i hi => (h.sub i hi).1) h₁) h₁ fun i hi => after_eq i hi
          obtain ⟨t', rfl, _⟩ := h.out
          have e : t'.fillIn _ = t := Den.sm.inj e
          refine shape_of_fill (θ := fun i => (U' i).2.some) (fun i a b => ?_) (by show (t'.fillIn _).Shape m; rw [e]; exact hs _ _ hq)
          cases (U' i).2 <;> simp [Kind.some]⟩ }
    Ask.congr (P := fun θ g => ∃ d : Den, (∃ t : Ty, d = .sm t ∧ t.WF K κ o ∧ Q θ t) ∧ P₂ θ d.ty g)
      (fun _ _ _ => ⟨fun ⟨_, ⟨t, e, h, hq⟩, h'⟩ => ⟨t, h, hq, by rw [e] at h'; exact h'⟩, fun ⟨t, h, hq, h'⟩ => ⟨_, ⟨t, rfl, h, hq⟩, h'⟩⟩) <|
    .after (P₂ := fun θ d g => P₂ θ d.ty g) (fun d => hl d.ty) a' fun n' U' S d hn hS hd hlow =>
      have e : d = Den.sm d.ty ∧ PWF U' K d.ty κ o := by obtain ⟨⟨t, rfl, h⟩, _⟩ := hd; exact ⟨rfl, h⟩
      (k n' U' S d.ty hn hS e.2 (by rw [e.1] at hlow; exact hlow) hd.2).congr fun θ g _ => by rw [show (d.fillIn θ).ty = d.ty.fillIn θ by rw [e.1]; rfl]

theorem local_ex {n : Nat} {Q : (Nat → Ty) → Ty → Prop} {P : Ty → Den → Ty → Prop} (h : ∀ θ θ₂ t, (∀ i, i < n → θ i = θ₂ i) → Q θ t → Q θ₂ t) :
    Local n fun θ g => ∃ t : Ty, Q θ t ∧ P t g t := fun θ θ₂ g he ⟨t, hq, hp⟩ => ⟨t, h θ θ₂ t he hq, hp⟩

/-- A type for a place where parameters may be mentioned -/
def AskT.open {n : Nat} {U : Unks} {K : List Kind} {κ : Kind} {o : Option Nat} {Q : (Nat → Ty) → Ty → Prop} (hq : ∀ θ, Sol U θ → ∀ t, t.WF K κ o → Q θ t → t.WF K κ) (a : AskT n U K κ Q) : AskT n U K κ Q o :=
  a.map fun a => match a with
    | .no h => .no fun θ g hθ ⟨t, e, hw, h'⟩ => h θ g hθ ⟨t, e, hq θ hθ t hw h', h'⟩
    | .ok n' U' S d a => .ok n' U' S d ⟨a.le, a.sub, by obtain ⟨t, e, h⟩ := a.out; exact ⟨t, e, h.relax⟩, a.low,
        fun θ θ' hθ hθ' he => by obtain ⟨t, e, hw, h⟩ := a.sound θ θ' hθ hθ' he; exact ⟨t, e, hw.relax, h⟩,
        fun θ g hθ ⟨t, e, hw, h'⟩ => a.complete θ g hθ ⟨t, e, hq θ hθ t hw h', h'⟩⟩

instance WTy.decShape : ∀ (m : Nat) (w : WTy), Decidable (w.Shape m)
  | 0, _ => .isTrue trivial
  | m + 1, .arr _ b => decShape m b
  | _ + 1, .int | _ + 1, .bool | _ + 1, .own _ | _ + 1, .path _ _ | _ + 1, .typ _ | _ + 1, .rcd _ | _ + 1, .nil | _ + 1, .cons _ _ _ | _ + 1, .ownA _ _ | _ + 1, .pathA _ _ _ | _ + 1, .bv _ _ | _ + 1, .same _ _ => .isFalse id

/-- What is left of a row without `ls`, which it must have; and it must be of kind `κs`. -/
def stripA {K : List Kind} (κs : List String) : (ls : List String) → {n : Nat} → {U : Unks} → (prev : List String) → (r : Ty) → ls.Nodup → PWF U K r (.row prev) → (∀ i ∈ r.unks, i < n) →
    AskT n U K (.row κs) fun θ ρ => (∀ l ∈ ls, ((r.fillIn θ).look l).isSome) ∧ ρ = (r.fillIn θ).without ls
  | [], n, U, prev, r, _, hr, hlr =>
    Ask.congr (P := fun θ d => ∃ a b : Ty, a.WF K (.row κs) ∧ b.WF K .ty ∧ r.fillIn θ = a ∧ d = .sm a)
      (fun θ d _ => ⟨fun ⟨a, _, ha, _, h, e⟩ => ⟨a, e, ha, by simp, by rw [without_nil, h]⟩, fun ⟨t, e, ht, _, h⟩ => ⟨t, .int, ht, trivial, by rw [h, without_nil], e⟩⟩) <|
    .expect (P₂ := fun _ a _ d => d = .sm a) K K (.row []) (.row κs) .ty r (fun a _ => a) (fun a _ => a) (hr.mono_row (by simp)) hlr (fun _ _ _ h _ => h.mono_row (by simp))
      (fun _ _ _ h => .inl h) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ h => h) fun n' U' S a b _ _ ha _ hla _ => .pure (.sm a) ⟨a, rfl, ha⟩ hla fun _ _ _ => Iff.rfl
  | l :: ls, n, U, prev, r, hn, hr, hlr =>
    if h : l ∈ prev then .no fun θ hθ t _ ⟨h', _⟩ => by have := h' l List.mem_cons_self; rw [look_of_WF (fillIn_WF hθ hr) h] at this; cases this else
    Ask.congr (P := fun θ d => ∃ a r' : Ty, a.WF K .ty ∧ r'.WF K (.row (l :: prev)) ∧ r.fillIn θ = r'.insert l a ∧
        ∃ ρ, d = .sm ρ ∧ ρ.WF K (.row κs) ∧ (∀ l ∈ ls, (r'.look l).isSome) ∧ ρ = r'.without ls)
      (fun θ d hθ => by
        have hn' := List.nodup_cons.mp hn
        have key : ∀ (a r' : Ty), r'.WF K (.row (l :: prev)) → r.fillIn θ = r'.insert l a → (r.fillIn θ).without (l :: ls) = r'.without ls ∧ ∀ m ∈ ls, (r.fillIn θ).look m = r'.look m := fun a r' hr' e =>
          ⟨by rw [show l :: ls = [l] ++ ls from rfl, ← without_without, e, without_insert (look_of_WF hr' List.mem_cons_self)],
            fun m hm => by rw [e]; exact look_insert_ne (by rintro rfl; exact hn'.1 hm) a r'⟩
        constructor
        · rintro ⟨a, r', ha, hr', e, ρ, e', hρ, h₁, h₂⟩
          have k := key a r' hr' e
          refine ⟨ρ, e', hρ, fun m hm => ?_, by rw [k.1]; exact h₂⟩
          rcases List.mem_cons.mp hm with rfl | hm
          · rw [e, look_insert (look_of_WF hr' List.mem_cons_self)]; rfl
          · rw [k.2 m hm]; exact h₁ m hm
        · rintro ⟨ρ, e', hρ, h₁, h₂⟩
          obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (h₁ l List.mem_cons_self)
          have hw := WF_look (fillIn_WF hθ hr) ha
          have e := (insert_look_without (fillIn_WF hθ hr) ha).symm
          have k := key a _ hw.2.2 e
          exact ⟨a, _, hw.2.1, hw.2.2, e, ρ, e', hρ, fun m hm => by rw [← k.2 m hm]; exact h₁ m (List.mem_cons_of_mem _ hm), by rw [← k.1]; exact h₂⟩) <|
    .expect (P₂ := fun _ _ r' d => ∃ ρ : Ty, d = .sm ρ ∧ ρ.WF K (.row κs) ∧ (∀ l ∈ ls, (r'.look l).isSome) ∧ ρ = r'.without ls) K K (.row prev) .ty (.row (l :: prev)) r
      (fun a r' => .cons l a r') (fun a r' => r'.insert l a) hr hlr (fun _ _ _ ha hr' => ⟨h, ha, hr'⟩) (fun _ _ _ h => List.mem_append.mp h) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ h => h)
      fun n' U' S a r' _ _ _ hr' _ hlr' => stripA κs ls (l :: prev) r' (List.nodup_cons.mp hn).2 hr' hlr'


/-- The fields of the module `x` without `ls` -/
def restA {K₀ K : List Kind} (hK : K₀ <+: K) (x : Nat) (ls κs : List String) {n : Nat} {U : Unks} (Γ : Den) (hΓ : Γ.PW U K₀) (hΓl : Γ.Low n) : AskT n U K (.row κs) fun θ t => RestIs K₀ (envOf (Γ.fillIn θ)) x ls t :=
  if hn : ls.Nodup then
    match he : (Γ.get x).bind Den.view with
    | none => .no fun θ _ t _ ⟨_, S, C, u, h₁, h₂, _⟩ => by
        have := env_iff.mp ⟨S, C, h₁, h₂⟩
        rw [get_fill] at this
        cases hx : Γ.get x with
        | none => rw [hx] at this; cases this
        | some E =>
          rw [hx] at this he
          simp only [Option.map_some, Option.bind_some] at this he
          rw [view_fill, he] at this; cases this
    | some u =>
      have hu : PWF U K₀ u .ty ∧ ∀ i ∈ u.unks, i < n := by
        obtain ⟨E, h₁, h₂⟩ := Option.bind_eq_some_iff.mp he; exact view_PW (get_PW hΓ h₁) (get_low hΓl h₁) h₂
      have hq : ∀ θ t, RestIs K₀ (envOf (Γ.fillIn θ)) x ls t ↔ ∃ r, u.fillIn θ = .rcd r ∧ (∀ l ∈ ls, (r.look l).isSome) ∧ t = r.without ls := fun θ t => by
        obtain ⟨E, h₁, h₂⟩ := Option.bind_eq_some_iff.mp he
        have hv : ((Γ.fillIn θ).get x).bind Den.view = some (u.fillIn θ) := by rw [get_fill, h₁]; simp [view_fill, h₂]
        constructor
        · rintro ⟨_, S, C, r, h₃, h₄, h₅⟩
          rw [env_iff.mp ⟨S, C, h₃, h₄⟩] at hv; exact ⟨r, (Option.some.inj hv).symm, h₅⟩
        · rintro ⟨r, e, h⟩; obtain ⟨S, C, h₃, h₄⟩ := (env_iff (K := K₀)).mpr hv; exact ⟨hn, S, C, r, h₃, by rw [← e]; exact h₄, h⟩
      Ask.congr (P := fun θ d => ∃ a b : Ty, a.WF K (.row []) ∧ b.WF K .ty ∧ u.fillIn θ = .rcd a ∧ ∃ t : Ty, d = .sm t ∧ t.WF K (.row κs) ∧ (∀ l ∈ ls, (a.look l).isSome) ∧ t = a.without ls)
        (fun θ d hθ => ⟨fun ⟨a, _, _, _, e, t, e', hw, h⟩ => ⟨t, e', hw, (hq θ t).mpr ⟨a, e, h⟩⟩, fun ⟨t, e', hw, h⟩ => by
          obtain ⟨a, e, h⟩ := (hq θ t).mp h
          exact ⟨a, .int, by have := fillIn_WF hθ (hu.1.of_prefix hK); rw [e] at this; exact this, trivial, e, t, e', hw, h⟩⟩) <|
      .expect (P₂ := fun _ a _ d => ∃ t : Ty, d = .sm t ∧ t.WF K (.row κs) ∧ (∀ l ∈ ls, (a.look l).isSome) ∧ t = a.without ls) K K .ty (.row []) .ty u (fun a _ => .rcd a) (fun a _ => .rcd a) (hu.1.of_prefix hK) hu.2
        (fun _ _ _ h _ => h) (fun _ _ _ h => .inl h) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ h => h) fun n' U' S a b _ _ ha _ hla _ => stripA κs ls [] a hn ha hla
  else .no fun _ _ _ _ h => hn h.1

/-- What a written type means, where the parameters `o` of a constructor may be mentioned -/
def resolveO {K₀ K ks : List Kind} (hK : K₀ <+: K) {o : Option Nat} : (w : WTy) → (κ : Kind) → {n : Nat} → {U : Unks} → (Γ : Den) → (own : Nat → Ty) → Γ.PW U K₀ → Γ.Low n → OwnOK n U K ks own →
    AskT n U K κ (fun θ t => Means K₀ Γ own w θ t K o) o
  | .int, .ty, _, _, _, _, _, _, _ => .known .int trivial (by simp [Ty.unks]) fun _ _ _ _ => Iff.rfl
  | .bool, .ty, _, _, _, _, _, _, _ => .known .bool trivial (by simp [Ty.unks]) fun _ _ _ _ => Iff.rfl
  | .nil, .row _, _, _, _, _, _, _, _ => .known .nil trivial (by simp [Ty.unks]) fun _ _ _ _ => Iff.rfl
  | .int, .row _, _, _, _, _, _, _, _ | .int, .con _, _, _, _, _, _, _, _ => .no fun _ _ t hw h => by rw [show t = _ from h] at hw; exact hw
  | .bool, .row _, _, _, _, _, _, _, _ | .bool, .con _, _, _, _, _, _, _, _ => .no fun _ _ t hw h => by rw [show t = _ from h] at hw; exact hw
  | .nil, .ty, _, _, _, _, _, _, _ | .nil, .con _, _, _, _, _, _, _, _ => .no fun _ _ t hw h => by rw [show t = _ from h] at hw; exact hw
  | .own i, κ, n, U, Γ, own, _, _, ho =>
    match hk : ks[i]? with
    | none =>
      have hn : own i = .nil := (ho i).elim (fun ⟨_, h, _⟩ => by rw [hk] at h; cases h) (·.2)
      match κ with
      | .ty | .con _ => .no fun θ _ t hw h => by rw [show t = (own i).fillIn θ from h, hn] at hw; exact hw
      | .row _ => .known .nil trivial (by simp [Ty.unks]) fun θ _ t _ => by show t = (own i).fillIn θ ↔ _; rw [hn]
    | some κ' =>
      have h : Pat n U K (own i) κ' :=
        (ho i).elim (fun ⟨_, h, h'⟩ => by rw [hk] at h; cases h; exact h') fun h => by rw [hk] at h; cases h.1
      match κ, κ' with
      | .ty, .ty => .known (own i) h.1.relax h.2 fun θ _ t _ => Iff.rfl
      | .con m, .con m' =>
        if e : m = m' then .known (own i) (by rw [e]; exact h.1.relax) h.2 fun θ _ t _ => Iff.rfl
        else .no fun θ hθ t hw h' => by rw [show t = _ from h'] at hw; exact e (Kind.con.inj (not_con (fillIn_WF hθ h.1) hw))
      | .ty, .con _ | .row _, .con _ => .no fun θ hθ t hw h' => by rw [show t = _ from h'] at hw; exact Kind.noConfusion (not_con (fillIn_WF hθ h.1) hw)
      | .con _, .ty | .con _, .row _ => .no fun θ hθ t hw h' => by rw [show t = _ from h'] at hw; exact Kind.noConfusion (not_con (hw.tighten (fillIn_WF hθ h.1).not_uses) (fillIn_WF hθ h.1))
      | .row ls, .row ls' =>
        .open (fun θ hθ t hw e => hw.tighten (by rw [show t = (own i).fillIn θ from e]; exact (fillIn_WF hθ h.1).not_uses)) <|
        Ask.congr (P := fun θ d => ∃ a b : Ty, a.WF K (.row ls) ∧ b.WF K .ty ∧ (own i).fillIn θ = a ∧ d = .sm a)
          (fun θ d _ => ⟨fun ⟨a, _, ha, _, h, e⟩ => ⟨a, e, ha, h.symm⟩, fun ⟨t, e, ht, h⟩ => ⟨t, .int, ht, trivial, h.symm, e⟩⟩) <|
        .expect (P₂ := fun _ a _ d => d = .sm a) K K (.row []) (.row ls) .ty (own i) (fun a _ => a) (fun a _ => a) (h.1.mono_row (by simp)) h.2 (fun _ _ _ h _ => h.mono_row (by simp))
          (fun _ _ _ h => .inl h) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ h => h) fun n' U' S a b _ _ ha _ hla _ => .pure (.sm a) ⟨a, rfl, ha⟩ hla fun _ _ _ => Iff.rfl
      | .row _, .ty => .no fun θ hθ t hw h' => by rw [show t = _ from h'] at hw; exact not_both₂ (fillIn_WF hθ h.1).relax hw
      | .ty, .row _ => .no fun θ hθ t hw h' => by rw [show t = _ from h'] at hw; exact not_both₂ hw (fillIn_WF hθ h.1).relax
  | .path x ls, κ, n, U, Γ, own, hΓ, hΓl, _ =>
    match he : (Γ.get x).bind Den.view with
    | none => .no fun θ _ t _ ⟨S, C, u, h₁, h₂, _⟩ => by
        have := env_iff.mp ⟨S, C, h₁, h₂⟩
        rw [get_fill] at this
        cases hx : Γ.get x with
        | none => rw [hx] at this; cases this
        | some E =>
          rw [hx] at this he
          simp only [Option.map_some, Option.bind_some] at this he
          rw [view_fill, he] at this; cases this
    | some u =>
      have hu : PWF U K₀ u .ty ∧ ∀ i ∈ u.unks, i < n := by
        obtain ⟨E, h₁, h₂⟩ := Option.bind_eq_some_iff.mp he; exact view_PW (get_PW hΓ h₁) (get_low hΓl h₁) h₂
      have hq : ∀ θ t, Means K₀ Γ own (.path x ls) θ t K o ↔ (u.fillIn θ).follow ls = some (.typ t) := fun θ t => by
        obtain ⟨E, h₁, h₂⟩ := Option.bind_eq_some_iff.mp he
        have hv : ((Γ.fillIn θ).get x).bind Den.view = some (u.fillIn θ) := by rw [get_fill, h₁]; simp [view_fill, h₂]
        constructor
        · rintro ⟨S, C, u', h₃, h₄, h₅⟩
          rw [env_iff.mp ⟨S, C, h₃, h₄⟩] at hv; rw [← Option.some.inj hv]; exact h₅
        · intro h; obtain ⟨S, C, h₃, h₄⟩ := (env_iff (K := K₀)).mpr hv; exact ⟨S, C, _, h₃, h₄, h⟩
      have hc : ∀ θ, Sol U θ → ∀ t, Means K₀ Γ own (.path x ls) θ t K o → t.WF K .ty := fun θ hθ t h =>
        WF_prefix hK (show t.WF K₀ .ty from follow_WF ls (t := .typ t) (fillIn_WF hθ hu.1) ((hq θ t).mp h))
      match κ with
      | .ty => .open (fun θ hθ t _ h => hc θ hθ t h) <| (follow_ask (K := K) ls u (hu.1.of_prefix hK) hu.2).congr fun θ d _ => exists_congr fun t => and_congr Iff.rfl (and_congr Iff.rfl (hq θ t).symm)
      | .row _ => .no fun θ hθ t hw h => not_both₂ (hc θ hθ t h).relax hw
      | .con _ => .no fun θ hθ t hw h => Kind.noConfusion (not_con (hw.tighten (hc θ hθ t h).not_uses) (hc θ hθ t h))
  | .same x ls, κ, n, U, Γ, own, hΓ, hΓl, _ =>
    have hc : ∀ θ, Sol U θ → ∀ t, RestIs K₀ (envOf (Γ.fillIn θ)) x ls t → t.WF K (.row []) := fun θ hθ t ⟨hn, S, C, r, h₁, h₂, h₃, e⟩ => by
      rw [e]; exact WF_prefix hK (WF_without ls hn (show r.WF K₀ (.row []) from envOf_WF (Den.fill_WF hθ hΓ) h₁ h₂) h₃)
    match κ with
    | .row κs => .open (fun θ hθ t hw h => hw.tighten (hc θ hθ t h).not_uses) (restA hK x ls κs Γ hΓ hΓl)
    | .ty => .no fun θ hθ t hw h => not_both₂ hw (hc θ hθ t h).relax
    | .con _ => .no fun θ hθ t hw h => Kind.noConfusion (not_con (hw.tighten (hc θ hθ t h).not_uses) (hc θ hθ t h))
  | .bv m i, .ty, _, _, _, _, _, _, _ =>
    if h : o = some m ∧ i ≤ m then .known (.bv m i) h (by simp [Ty.unks]) fun _ _ _ _ => Iff.rfl
    else .no fun _ _ t hw h' => by rw [show t = _ from h'] at hw; exact h hw
  | .bv _ _, .row _, _, _, _, _, _, _, _ | .bv _ _, .con _, _, _, _, _, _, _, _ => .no fun _ _ t hw h => by rw [show t = _ from h] at hw; exact hw
  | .ownA i a, κ, n, U, Γ, own, hΓ, hΓl, ho =>
    match hk : ks[i]? with
    | none =>
      have hn : own i = .nil := (ho i).elim (fun ⟨_, h, _⟩ => by rw [hk] at h; cases h) (·.2)
      .no fun θ _ t hw ⟨u, _, ⟨_, h, _⟩, _⟩ => by
        simp only [hn, fillIn] at h; exact h
    | some κ' =>
      have h : Pat n U K (own i) κ' :=
        (ho i).elim (fun ⟨_, h, h'⟩ => by rw [hk] at h; cases h; exact h') fun h => by rw [hk] at h; cases h.1
      match κ', h with
      | .ty, h | .row _, h => .no fun θ hθ t hw ⟨u, _, ⟨_, h', _⟩, _⟩ => Kind.noConfusion (not_con h' (fillIn_WF hθ h.1))
      | .con m, h =>
        have hw₀ : ∀ θ, Sol U θ → ((own i).fillIn θ).WF K (.con m) := fun θ hθ => fillIn_WF hθ h.1
        if hc : a.Shape m ∧ κ = .ty then
          Ask.congr (P := fun θ d => ∃ u : Ty, u.WF K .ty o ∧ Means K₀ Γ own a θ u K o ∧ d = .sm (((own i).fillIn θ).appTy u))
            (fun θ d hθ => ⟨fun ⟨u, hu, h, e⟩ => ⟨_, e, by rw [hc.2]; exact appTy_WF (hw₀ θ hθ) hu (WTy.Is_shape hc.1 h), u, rfl, ⟨m, hw₀ θ hθ, hc.1⟩, hu, h⟩, fun ⟨t, e, _, u, e', _, hu, h⟩ => ⟨u, hu, h, by rw [e, e']⟩⟩) <|
          AskT.nextS (P₂ := fun θ u d => d = .sm (((own i).fillIn θ).appTy u)) (resolveO hK a .ty Γ own hΓ hΓl ho) (fun _ _ h => WTy.Is_shape hc.1 h)
            (fun u θ θ₂ d he e => by dsimp only; rw [← fill_low h.2 he]; exact e) fun n₁ U₁ S₁ u _ hS hu hlow hs =>
          have hp₁ := sub_PWF hS h.1 h.2
          .pure (.sm (((own i).fillIn S₁).appTy u)) ⟨_, rfl, by rw [hc.2]; exact PWF_appTy hp₁ (fill_known (h.3 id)) hu hs⟩
            (fun j hj => (appTy_unks hj).elim (sub_low hS h.2 j) (hlow j)) fun θ g hθ => by
              rw [← Ans.fill_after (n' := n₁) (fun i hi => (hS i hi).1) θ h.1 h.2, Den.fillIn, fill_appTy hθ hp₁ (fill_known (h.3 id)) hs]
        else .no fun θ hθ t hw ⟨u, e, ⟨m', h', hs⟩, hu, h₁⟩ => by
          obtain rfl : m' = m := (Kind.con.inj (not_con h' (hw₀ θ hθ))).symm
          rw [e] at hw
          exact hc ⟨hs, appTy_ty (hw₀ θ hθ) hu (WTy.Is_shape hs h₁) hw⟩
  | .pathA x ls a, κ, n, U, Γ, own, hΓ, hΓl, ho =>
    match he : (Γ.get x).bind (Den.conV ls) with
    | none => .no fun θ _ t _ ⟨S, C, _, b, _, h₁, h₂, _⟩ => by
        have := env_con.mp ⟨S, C, h₁, h₂⟩
        rw [get_fill] at this
        cases hx : Γ.get x with
        | none => rw [hx] at this; cases this
        | some E =>
          rw [hx] at this he
          simp only [Option.map_some, Option.bind_some] at this he
          rw [conV_fill, he] at this; cases this
    | some b₀ =>
      let m := b₀.lamN
      let b := b₀.lamB
      have hb₀ : b₀ = .lam m b ∧ PWF U K₀ b .ty (some m) ∧ ∀ i ∈ b.unks, i < n := by
        obtain ⟨E, h₁, h₂⟩ := Option.bind_eq_some_iff.mp he; exact conV_PW (get_PW hΓ h₁) (get_low hΓl h₁) h₂
      have hb := hb₀.2
      have hq : ∀ θ t, Means K₀ Γ own (.pathA x ls a) θ t K o ↔ ∃ u : Ty, t = (b.fillIn θ).inst u ∧ a.Shape m ∧ u.WF K .ty o ∧ Means K₀ Γ own a θ u K o := fun θ t => by
        obtain ⟨E, h₁, h₂⟩ := Option.bind_eq_some_iff.mp he
        have hv : ((Γ.fillIn θ).get x).bind (Den.conV ls) = some (.lam m (b.fillIn θ)) := by rw [get_fill, h₁]; simp only [Option.map_some, Option.bind_some, conV_fill, h₂]; rw [hb₀.1]; rfl
        constructor
        · rintro ⟨S, C, m', b', u, h₃, h₄, h₅⟩
          rw [env_con.mp ⟨S, C, h₃, h₄⟩] at hv; cases hv; exact ⟨u, h₅⟩
        · rintro ⟨u, h⟩; obtain ⟨S, C, h₃, h₄⟩ := env_con.mpr hv; exact ⟨S, C, _, _, u, h₃, h₄, h⟩
      if hc : a.Shape m ∧ κ = .ty then
        have hp := hb.1.of_prefix hK
        Ask.congr (P := fun θ d => ∃ u : Ty, u.WF K .ty o ∧ Means K₀ Γ own a θ u K o ∧ d = .sm ((b.fillIn θ).inst u))
          (fun θ d hθ => ⟨fun ⟨u, hu, h, e⟩ => ⟨_, e, by rw [hc.2]; exact inst_WF hu (WTy.Is_shape hc.1 h) (fillIn_WF hθ hp), (hq θ _).mpr ⟨u, rfl, hc.1, hu, h⟩⟩,
            fun ⟨t, e, _, h⟩ => by obtain ⟨u, e', _, hu, h⟩ := (hq θ t).mp h; exact ⟨u, hu, h, by rw [e, e']⟩⟩) <|
        AskT.nextS (P₂ := fun θ u d => d = .sm ((b.fillIn θ).inst u)) (resolveO hK a .ty Γ own hΓ hΓl ho) (fun _ _ h => WTy.Is_shape hc.1 h)
          (fun u θ θ₂ d he h => by dsimp only; rw [← fill_low hb.2 he]; exact h) fun n₁ U₁ S₁ u _ hS hu hlow hs =>
        have hp₁ := sub_PWF hS hp hb.2
        .pure (.sm ((b.fillIn S₁).inst u)) ⟨_, rfl, by rw [hc.2]; exact PWF_inst hu hs hp₁⟩
          (fun j hj => (inst_unks hj).elim (sub_low hS hb.2 j) (hlow j)) fun θ g hθ => by
            rw [← Ans.fill_after (n' := n₁) (fun i hi => (hS i hi).1) θ hp hb.2, Den.fillIn, fill_inst hθ hs hp₁]
      else .no fun θ hθ t hw h => by
        obtain ⟨u, e, hs, hu, h₁⟩ := (hq θ t).mp h
        rw [e] at hw
        exact hc ⟨hs, appTy_ty (c := .lam m (b.fillIn θ)) ⟨rfl, fillIn_WF hθ (hb.1.of_prefix hK)⟩ hu (WTy.Is_shape hs h₁) hw⟩
  | .arr a b, .row _, _, _, _, _, _, _, _ | .arr a b, .con _, _, _, _, _, _, _, _ => .no fun _ _ t hw ⟨_, _, e, _⟩ => by rw [e] at hw; exact hw
  | .typ a, .row _, _, _, _, _, _, _, _ | .typ a, .con _, _, _, _, _, _, _, _ => .no fun _ _ t hw ⟨_, e, _⟩ => by rw [e] at hw; exact hw
  | .rcd a, .row _, _, _, _, _, _, _, _ | .rcd a, .con _, _, _, _, _, _, _, _ => .no fun _ _ t hw ⟨_, e, _⟩ => by rw [e] at hw; exact hw
  | .cons l a r, .ty, _, _, _, _, _, _, _ | .cons l a r, .con _, _, _, _, _, _, _, _ => .no fun _ _ t hw ⟨t₁, t₂, e, _⟩ => by
      rw [e] at hw; cases t₂ with
      | cons m c r => by_cases h : l < m <;> simp [Ty.insert, h, WF] at hw
      | _ => simp [Ty.insert, WF] at hw
  | .arr a b, .ty, n, U, Γ, own, hΓ, hΓl, ho =>
    Ask.congr (P := fun θ d => ∃ t₁ : Ty, t₁.WF K .ty o ∧ Means K₀ Γ own a θ t₁ K o ∧ ∃ t₂ : Ty, t₂.WF K .ty o ∧ Means K₀ Γ own b θ t₂ K o ∧ d = .sm (.arr t₁ t₂))
      (fun θ d _ => ⟨fun ⟨t₁, w₁, h₁, t₂, w₂, h₂, e⟩ => ⟨_, e, ⟨w₁, w₂⟩, t₁, t₂, rfl, h₁, h₂⟩, fun ⟨_, e, w, t₁, t₂, e', h₁, h₂⟩ => by subst e'; exact ⟨t₁, w.1, h₁, t₂, w.2, h₂, e⟩⟩) <|
    AskT.next (P₂ := fun θ t₁ d => ∃ t₂ : Ty, t₂.WF K .ty o ∧ Means K₀ Γ own b θ t₂ K o ∧ d = .sm (.arr t₁ t₂)) (resolveO hK a .ty Γ own hΓ hΓl ho)
      (fun t₁ θ θ₂ d he ⟨t₂, w₂, h₂, e⟩ => ⟨t₂, w₂, h₂.low hΓl ho he, e⟩) fun n₁ U₁ S₁ t₁ _ hS hw hlow =>
    Ask.congr (P := fun θ d => ∃ t₂ : Ty, t₂.WF K .ty o ∧ Means K₀ (Γ.fillIn S₁) (fun i => (own i).fillIn S₁) b θ t₂ K o ∧ d = .sm (.arr (t₁.fillIn θ) t₂))
      (fun θ d _ => exists_congr fun t₂ => and_congr Iff.rfl (and_congr (Means.after hS hΓ hΓl ho b θ t₂) Iff.rfl)) <|
    AskT.next (P₂ := fun θ t₂ d => d = .sm (.arr (t₁.fillIn θ) t₂)) (resolveO hK b .ty _ _ (Den.sub_PW hS hΓ hΓl) (Den.sub_low hS hΓl) (ho.sub hS))
      (fun t₂ θ θ₂ d he h => by rw [h, fill_low hlow he]) fun n₂ U₂ S₂ t₂ _ hS₂ hw₂ hlow₂ =>
    .pure (.sm (.arr (t₁.fillIn S₂) t₂)) ⟨_, rfl, sub_PWF hS₂ hw hlow, hw₂⟩ (fun i hi => (List.mem_append.mp hi).elim (sub_low hS₂ hlow i) (hlow₂ i))
      fun θ g _ => by rw [← Ans.fill_after (n' := n₂) (fun i hi => (hS₂ i hi).1) θ hw hlow]; rfl
  | .typ a, .ty, n, U, Γ, own, hΓ, hΓl, ho =>
    Ask.congr (P := fun θ d => ∃ t₁ : Ty, t₁.WF K .ty o ∧ Means K₀ Γ own a θ t₁ K o ∧ d = .sm (.typ t₁))
      (fun θ d _ => ⟨fun ⟨t₁, w₁, h₁, e⟩ => ⟨_, e, w₁, t₁, rfl, h₁⟩, fun ⟨_, e, w, t₁, e', h₁⟩ => by subst e'; exact ⟨t₁, w, h₁, e⟩⟩) <|
    AskT.next (P₂ := fun _ t₁ d => d = .sm (.typ t₁)) (resolveO hK a .ty Γ own hΓ hΓl ho) (fun _ _ _ _ _ h => h) fun n₁ U₁ S₁ t₁ _ _ hw hlow =>
    .pure (.sm (.typ t₁)) ⟨_, rfl, hw⟩ hlow fun _ _ _ => Iff.rfl
  | .rcd a, .ty, n, U, Γ, own, hΓ, hΓl, ho =>
    Ask.congr (P := fun θ d => ∃ t₁ : Ty, t₁.WF K (.row []) o ∧ Means K₀ Γ own a θ t₁ K o ∧ d = .sm (.rcd t₁))
      (fun θ d _ => ⟨fun ⟨t₁, w₁, h₁, e⟩ => ⟨_, e, w₁, t₁, rfl, h₁⟩, fun ⟨_, e, w, t₁, e', h₁⟩ => by subst e'; exact ⟨t₁, w, h₁, e⟩⟩) <|
    AskT.next (P₂ := fun _ t₁ d => d = .sm (.rcd t₁)) (resolveO hK a (.row []) Γ own hΓ hΓl ho) (fun _ _ _ _ _ h => h) fun n₁ U₁ S₁ t₁ _ _ hw hlow =>
    .pure (.sm (.rcd t₁)) ⟨_, rfl, hw⟩ hlow fun _ _ _ => Iff.rfl
  | .cons l a r, .row ls, n, U, Γ, own, hΓ, hΓl, ho =>
    if hl : l ∈ ls then .no fun _ _ t hw ⟨t₁, t₂, e, _⟩ => by rw [e] at hw; exact (WF_of_insert hw).1 hl else
    Ask.congr (P := fun θ d => ∃ t₁ : Ty, t₁.WF K .ty o ∧ Means K₀ Γ own a θ t₁ K o ∧ ∃ t₂ : Ty, t₂.WF K (.row (l :: ls)) o ∧ Means K₀ Γ own r θ t₂ K o ∧ d = .sm (t₂.insert l t₁))
      (fun θ d _ => ⟨fun ⟨t₁, w₁, h₁, t₂, w₂, h₂, e⟩ => ⟨_, e, WF_insert hl w₁ w₂, t₁, t₂, rfl, h₁, h₂⟩,
        fun ⟨_, e, w, t₁, t₂, e', h₁, h₂⟩ => by subst e'; have := WF_of_insert w; exact ⟨t₁, this.2.1, h₁, t₂, this.2.2, h₂, e⟩⟩) <|
    AskT.next (P₂ := fun θ t₁ d => ∃ t₂ : Ty, t₂.WF K (.row (l :: ls)) o ∧ Means K₀ Γ own r θ t₂ K o ∧ d = .sm (t₂.insert l t₁)) (resolveO hK a .ty Γ own hΓ hΓl ho)
      (fun t₁ θ θ₂ d he ⟨t₂, w₂, h₂, e⟩ => ⟨t₂, w₂, h₂.low hΓl ho he, e⟩) fun n₁ U₁ S₁ t₁ _ hS hw hlow =>
    Ask.congr (P := fun θ d => ∃ t₂ : Ty, t₂.WF K (.row (l :: ls)) o ∧ Means K₀ (Γ.fillIn S₁) (fun i => (own i).fillIn S₁) r θ t₂ K o ∧ d = .sm (t₂.insert l (t₁.fillIn θ)))
      (fun θ d _ => exists_congr fun t₂ => and_congr Iff.rfl (and_congr (Means.after hS hΓ hΓl ho r θ t₂) Iff.rfl)) <|
    AskT.next (P₂ := fun θ t₂ d => d = .sm (t₂.insert l (t₁.fillIn θ))) (resolveO hK r (.row (l :: ls)) _ _ (Den.sub_PW hS hΓ hΓl) (Den.sub_low hS hΓl) (ho.sub hS))
      (fun t₂ θ θ₂ d he h => by rw [h, fill_low hlow he]) fun n₂ U₂ S₂ t₂ _ hS₂ hw₂ hlow₂ =>
    .pure (.sm (.cons l (t₁.fillIn S₂) t₂)) ⟨_, rfl, hl, sub_PWF hS₂ hw hlow, hw₂⟩ (fun i hi => (List.mem_append.mp hi).elim (sub_low hS₂ hlow i) (hlow₂ i))
      fun θ g _ => by rw [← Ans.fill_after (n' := n₂) (fun i hi => (hS₂ i hi).1) θ hw hlow]; rfl

/-- What a written type means -/
def resolve {K₀ K ks : List Kind} (hK : K₀ <+: K) (w : WTy) (κ : Kind) {n : Nat} {U : Unks} (Γ : Den) (own : Nat → Ty) (hΓ : Γ.PW U K₀) (hΓl : Γ.Low n) (ho : OwnOK n U K ks own) :
    AskT n U K κ (fun θ t => Means K₀ Γ own w θ t K) := resolveO hK w κ Γ own hΓ hΓl ho

end OneML.Principal
