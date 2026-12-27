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
  | .tc t => t.unks
  | .mod r b => r.unks ++ b.unks
  | .fct _ _ Γ => Γ.unks
  | .poly _ Γ a => Γ.unks ++ a.unks
  | .nil | .tail _ => []
  | .bind d Γ => d.unks ++ Γ.unks
  | .field _ d b => d.unks ++ b.unks

def belowB (n : Nat) : Den → Bool
  | .sm t => t.belowB n
  | .tc t => t.belowB n
  | .mod r b => r.belowB n && b.belowB n
  | .fct _ _ Γ => Γ.belowB n
  | .poly _ Γ a => Γ.belowB n && a.belowB n
  | .nil | .tail _ => true
  | .bind d Γ => d.belowB n && Γ.belowB n
  | .field _ d b => d.belowB n && b.belowB n

theorem low_iff {n : Nat} : ∀ {d : Den}, d.Low n ↔ ∀ i ∈ d.unks, i < n
  | .sm _ => Iff.rfl
  | .tc _ => Iff.rfl
  | .mod _ b => by simp only [Low, unks, List.mem_append, or_imp, forall_and, low_iff (d := b)]
  | .fct _ _ Γ => low_iff (d := Γ)
  | .poly _ Γ a => by simp only [Low, unks, List.mem_append, or_imp, forall_and, low_iff (d := Γ), low_iff (d := a)]
  | .nil | .tail _ => by simp [Low, unks]
  | .bind d Γ => by simp only [Low, unks, List.mem_append, or_imp, forall_and, low_iff (d := d), low_iff (d := Γ)]
  | .field _ d b => by simp only [Low, unks, List.mem_append, or_imp, forall_and, low_iff (d := d), low_iff (d := b)]

theorem below_of_fill {θ : Nat → Ty} {n : Nat} : ∀ {d : Den}, (d.fillIn θ).Cs (· < n) → d.belowB n = true ∧ ∀ i ∈ d.unks, (θ i).Below n
  | .sm t, h => Ty.below_of_fill (t := t) (below_of_cs h)
  | .tc t, h => Ty.below_of_fill (t := t) (below_of_cs h)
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
  | .tc t, h, h' => (Principal.unk_info (t := t) (κ := .ty) h h').1
  | .mod _ _, h, h' => (List.mem_append.mp h').elim (fun h' => (Principal.unk_info h.1 h').1) fun h' => unk_info h.2 h'
  | .fct _ _ Γ, h, h' => unk_info (d := Γ) h.2 h'
  | .poly _ _ _, h, h' => (List.mem_append.mp h').elim (unk_info h.1) (unk_info h.2)
  | .nil, _, h' | .tail _, _, h' => by simp [unks] at h'
  | .bind _ _, h, h' => (List.mem_append.mp h').elim (unk_info h.1) (unk_info h.2)
  | .field _ _ _, h, h' => (List.mem_append.mp h').elim (unk_info h.2.1) (unk_info h.2.2)

theorem PW.shrink {U U' : Unks} {K K' : List Kind} (hK : K' <+: K) : ∀ {d : Den}, d.PW U K → d.belowB K'.length = true →
    (∀ k ∈ d.unks, (U' k).1 <+: K' ∧ (U k).2.Le (U' k).2) → d.PW U' K'
  | .sm t, h, hb, hu => PWF.shrink (t := t) (κ := .ty) hK h hb hu
  | .tc t, h, hb, hu => PWF.shrink (t := t) (κ := .ty) hK h hb hu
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
  | .tc t => t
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

theorem inst_unks {a : Ty} {i : Nat} : ∀ {b : Ty}, i ∈ (b.inst a).unks → i ∈ b.unks ∨ i ∈ a.unks
  | .arr _ _, h | .cons _ _ _, h => (List.mem_append.mp h).elim (fun h => (inst_unks h).imp (List.mem_append_left _) id) fun h => (inst_unks h).imp (List.mem_append_right _) id
  | .typ b, h | .rcd b, h | .app _ b, h => inst_unks (b := b) h
  | .bv, h => .inr h
  | .int, h | .bool, h | .con _, h | .unk _, h | .nil, h | .lam _, h => .inl h

theorem appTy_unks {c a : Ty} {i : Nat} (h : i ∈ (appTy c a).unks) : i ∈ c.unks ∨ i ∈ a.unks := by
  cases c with
  | lam b => exact inst_unks (b := b) h
  | con _ => exact .inr h
  | _ => simp [appTy, Ty.unks] at h

theorem PWF_inst {U : Unks} {K : List Kind} {o : Bool} {a : Ty} (ha : PWF U K a .ty o) : ∀ {b : Ty} {κ : Kind}, PWF U K b κ true → PWF U K (b.inst a) κ o
  | .int, .ty, _ | .bool, .ty, _ | .nil, .row _, _ => trivial
  | .con _, .ty, h | .con _, .row _, h | .con _, .con, h | .unk _, .ty, h | .unk _, .row _, h | .unk _, .con, h | .lam _, .con, h => h
  | .arr _ _, .ty, h => ⟨PWF_inst ha h.1, PWF_inst ha h.2⟩
  | .typ b, .ty, h => PWF_inst ha (b := b) (κ := .ty) h
  | .rcd b, .ty, h => PWF_inst ha (b := b) (κ := .row []) h
  | .cons _ _ _, .row _, h => ⟨h.1, PWF_inst ha h.2.1, PWF_inst ha h.2.2⟩
  | .app _ _, .ty, h => ⟨h.1, PWF_inst ha h.2⟩
  | .bv, .ty, _ => ha

theorem PWF_appTy {U : Unks} {K : List Kind} {o : Bool} {c a : Ty} (hc : PWF U K c .con) (hn : ∀ i, c ≠ .unk i) (ha : PWF U K a .ty o) : PWF U K (appTy c a) .ty o := by
  cases c with
  | con _ => exact ⟨hc, ha⟩
  | lam b => exact PWF_inst ha (b := b) hc
  | unk i => exact absurd rfl (hn i)
  | _ => exact hc.elim

theorem fill_inst {U : Unks} {K : List Kind} {θ : Nat → Ty} (hθ : Sol U θ) (a : Ty) : ∀ {b : Ty} {κ : Kind}, PWF U K b κ true → (b.inst a).fillIn θ = (b.fillIn θ).inst (a.fillIn θ)
  | .int, _, _ | .bool, _, _ | .nil, _, _ | .con _, _, _ | .bv, _, _ | .lam _, _, _ => rfl
  | .unk i, _, _ => (inst_closed (hθ i)).symm
  | .arr _ _, .ty, h => by simp only [inst, fillIn, fill_inst hθ a h.1, fill_inst hθ a h.2]
  | .typ b, .ty, h => by simp only [inst, fillIn, fill_inst hθ a (b := b) (κ := .ty) h]
  | .rcd b, .ty, h => by simp only [inst, fillIn, fill_inst hθ a (b := b) (κ := .row []) h]
  | .app _ _, .ty, h => by simp only [inst, fillIn, fill_inst hθ a h.2]
  | .cons l b r, .row _, h => by simp only [inst, fillIn]; rw [inst_insert (fillIn_WF hθ h.2.2), fill_inst hθ a h.2.1, fill_inst hθ a h.2.2]

theorem fill_appTy {U : Unks} {K : List Kind} {θ : Nat → Ty} (hθ : Sol U θ) {c : Ty} (hc : PWF U K c .con) (hn : ∀ i, c ≠ .unk i) (a : Ty) :
    (appTy c a).fillIn θ = appTy (c.fillIn θ) (a.fillIn θ) := by
  cases c with
  | con _ => rfl
  | lam b => exact fill_inst hθ a (b := b) hc
  | unk i => exact absurd rfl (hn i)
  | _ => exact hc.elim

def Ty.usesB : Ty → Bool
  | .bv => true
  | .arr a b => a.usesB || b.usesB
  | .typ a | .rcd a | .app _ a => a.usesB
  | .cons _ a r => a.usesB || r.usesB
  | _ => false

theorem Ty.usesB_iff : ∀ {t : Ty}, t.usesB = true ↔ t.Uses
  | .bv => by simp [usesB, Uses]
  | .arr a b | .cons _ a b => by simp only [usesB, Uses, Bool.or_eq_true, usesB_iff (t := a), usesB_iff (t := b)]
  | .typ a | .rcd a | .app _ a => by simp only [usesB, Uses, usesB_iff (t := a)]
  | .int | .bool | .con _ | .unk _ | .nil | .lam _ => by simp [usesB, Uses]

theorem PWF.tighten {U : Unks} {K : List Kind} : ∀ {t : Ty} {κ : Kind}, PWF U K t κ true → ¬ t.Uses → PWF U K t κ
  | .int, .ty, _, _ | .bool, .ty, _, _ | .nil, .row _, _, _ => trivial
  | .con _, .ty, h, _ | .con _, .row _, h, _ | .con _, .con, h, _ | .unk _, .ty, h, _ | .unk _, .row _, h, _ | .unk _, .con, h, _ | .lam _, .con, h, _ => h
  | .arr _ _, .ty, h, h' => ⟨h.1.tighten fun h => h' (.inl h), h.2.tighten fun h => h' (.inr h)⟩
  | .typ a, .ty, h, h' => PWF.tighten (t := a) (κ := .ty) h h'
  | .rcd a, .ty, h, h' => PWF.tighten (t := a) (κ := .row []) h h'
  | .cons _ _ _, .row _, h, h' => ⟨h.1, h.2.1.tighten fun h => h' (.inl h), h.2.2.tighten fun h => h' (.inr h)⟩
  | .app _ _, .ty, h, h' => ⟨h.1, h.2.tighten h'⟩
  | .bv, .ty, _, h => absurd trivial h

theorem uses_insert {l : String} {a : Ty} : ∀ {r : Ty}, a.Uses ∨ r.Uses → (r.insert l a).Uses := by
  intro r
  induction r with
  | cons m c r _ ih => intro h; by_cases h' : l < m <;> simp only [Ty.insert, h', ite_true, ite_false, Ty.Uses] at h ⊢ <;> grind
  | _ => intro h; exact h

theorem uses_fill (θ : Nat → Ty) : ∀ {t : Ty}, t.Uses → (t.fillIn θ).Uses
  | .bv, _ => trivial
  | .arr _ _, h => h.imp (uses_fill θ) (uses_fill θ)
  | .cons _ _ _, h => uses_insert (h.imp (uses_fill θ) (uses_fill θ))
  | .typ a, h | .rcd a, h | .app _ a, h => uses_fill θ (t := a) h

/-- If applying `c` gives a type, that is its kind, and `c` is a type constructor. -/
theorem appTy_kind {N : List Kind} {c a : Ty} {k k' : Kind} {o : Bool} (h : (appTy c a).WF N k o) (hc : c.WF N k') : k' = .con := by
  cases c with
  | con c =>
    have : (Ty.con c).WF N .con := by cases k <;> first | exact h.1 | exact h.elim
    exact not_con this hc
  | lam b => cases k' <;> first | rfl | exact hc.elim
  | _ => cases k <;> exact h.elim

theorem appTy_ty {N : List Kind} {c a : Ty} {k : Kind} {o : Bool} (hc : c.WF N .con) (ha : a.WF N .ty true) (h : (appTy c a).WF N k o) : k = .ty := by
  have h' : (appTy c a).WF N k true := by cases o with | true => exact h | false => exact h.relax
  have h₀ := appTy_WF hc ha
  cases k with
  | ty => rfl
  | row _ => exact (not_both₂ h₀ h').elim
  | con => generalize appTy c a = t at h₀ h'; cases t <;> first | exact h₀.elim | exact h'.elim | (rename_i i; have h₀ : N[i]? = _ := h₀.1; exact h'.elim) | (simp only [WF] at h₀ h'; rw [h₀] at h'; cases h')

/-! ## Written types -/

abbrev TyShape (K : List Kind) (κ : Kind) (o : Bool := false) : Shape := fun U _ d => ∃ t, d = .sm t ∧ PWF U K t κ o

/-- An answer that is a type in scope `K`, of kind `κ`, with `Q` about its meaning -/
abbrev AskT (n : Nat) (U : Unks) (K : List Kind) (κ : Kind) (Q : (Nat → Ty) → Ty → Prop) (o : Bool := false) := Ask n U (TyShape K κ o) fun θ d => ∃ t, d = .sm t ∧ t.WF K κ o ∧ Q θ t

section
variable {n : Nat} {U : Unks} {K : List Kind} {κ : Kind} {o : Bool}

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
  | .sm _, _ | .tc _, _ | .mod _ _, _ | .fct _ _ _, _ | .poly _ _ _, _ | .nil, _ | .tail _, _ | .field _ _ _, _ => by simp [Den.fillIn, Den.get]

theorem view_fill (θ : Nat → Ty) : ∀ d : Den, (d.fillIn θ).view = d.view.map (fillIn θ)
  | .poly _ _ a => by cases a <;> rfl
  | .sm _ | .tc _ | .mod _ _ | .fct _ _ _ | .nil | .tail _ | .bind _ _ | .field _ _ _ => rfl

theorem get_PW {U : Unks} {K : List Kind} {E : Den} : ∀ {Γ : Den} {x : Nat}, Γ.PW U K → Γ.get x = some E → E.PW U K
  | .bind _ _, 0, h, h' => by cases h'; exact h.1
  | .bind _ Γ, x + 1, h, h' => get_PW (Γ := Γ) (x := x) h.2 h'
  | .sm _, _, _, h | .tc _, _, _, h | .mod _ _, _, _, h | .fct _ _ _, _, _, h | .poly _ _ _, _, _, h | .nil, _, _, h | .tail _, _, _, h | .field _ _ _, _, _, h => by cases h

theorem get_low {n : Nat} {E : Den} : ∀ {Γ : Den} {x : Nat}, Γ.Low n → Γ.get x = some E → E.Low n
  | .bind _ _, 0, h, h' => by cases h'; exact h.1
  | .bind _ Γ, x + 1, h, h' => get_low (Γ := Γ) (x := x) h.2 h'
  | .sm _, _, _, h | .tc _, _, _, h | .mod _ _, _, _, h | .fct _ _ _, _, _, h | .poly _ _ _, _, _, h | .nil, _, _, h | .tail _, _, _, h | .field _ _ _, _, _, h => by cases h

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
  | .sm _ | .tc _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .tail _ | .bind _ _ => rfl

theorem look_PWD {U : Unks} {K : List Kind} {l : String} {d' : Den} : ∀ {d : Den}, d.PW U K → d.look l = some d' → d'.PW U K
  | .field l' d b, h, h' => by
    by_cases e : l = l'
    · simp only [Den.look, e, ite_true, Option.some.injEq] at h'; exact h' ▸ h.2.1
    · simp only [Den.look, e, ite_false] at h'; exact look_PWD h.2.2 h'
  | .sm _, _, h | .tc _, _, h | .mod _ _, _, h | .fct _ _ _, _, h | .poly _ _ _, _, h | .nil, _, h | .tail _, _, h | .bind _ _, _, h => by cases h

theorem look_lowD {n : Nat} {l : String} {d' : Den} : ∀ {d : Den}, d.Low n → d.look l = some d' → d'.Low n
  | .field l' d b, h, h' => by
    by_cases e : l = l'
    · simp only [Den.look, e, ite_true, Option.some.injEq] at h'; exact h' ▸ h.1
    · simp only [Den.look, e, ite_false] at h'; exact look_lowD h.2 h'
  | .sm _, _, h | .tc _, _, h | .mod _ _, _, h | .fct _ _ _, _, h | .poly _ _ _, _, h | .nil, _, h | .tail _, _, h | .bind _ _, _, h => by cases h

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
  | tc t => exact conAt_fill θ ls (.tc t)
  | mod r b => exact conAt_fill θ ls (.mod r b)
  | fct g e Γ => exact conAt_fill θ ls (.fct g e Γ)
  | nil => exact conAt_fill θ ls .nil
  | tail k => exact conAt_fill θ ls (.tail k)
  | bind d Γ => exact conAt_fill θ ls (.bind d Γ)
  | field l d b => exact conAt_fill θ ls (.field l d b)

theorem conAt_PW {U : Unks} {K : List Kind} {n : Nat} {b : Ty} : ∀ (ls : List String) {d : Den}, d.PW U K → d.Low n → d.conAt ls = some b → PWF U K b .ty true ∧ ∀ i ∈ b.unks, i < n
  | [], d, h, hl, h' => by cases d <;> first | (cases h'; exact ⟨h, hl⟩) | cases h'
  | l :: ls, d, h, hl, h' => by
    cases d with
    | mod r big => obtain ⟨g, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h'; exact conAt_PW ls (look_PWD h.2 h₁) (look_lowD hl.2 h₁) h₂
    | _ => cases h'

theorem conV_PW {U : Unks} {K : List Kind} {n : Nat} {b : Ty} {ls : List String} {d : Den} (h : d.PW U K) (hl : d.Low n) (h' : d.conV ls = some b) :
    PWF U K b .ty true ∧ ∀ i ∈ b.unks, i < n := by
  cases d with
  | poly _ _ a => exact conAt_PW ls (d := a) h.2 hl.2 h'
  | sm t => exact conAt_PW ls (d := .sm t) h hl h'
  | tc t => exact conAt_PW ls (d := .tc t) h hl h'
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

theorem Is_own {K : List Kind} {Γ : Env} {own own' : Nat → Ty} : ∀ {w : WTy} {t : Ty} {N : List Kind}, (∀ i ∈ w.owns, own i = own' i) → w.Is K Γ own t N → w.Is K Γ own' t N
  | .own i, _, _, h, h' => (show _ = _ from h').trans (h i (List.mem_singleton.mpr rfl))
  | .arr _ _, _, _, h, ⟨t₁, t₂, e, h₁, h₂⟩ => ⟨t₁, t₂, e, Is_own (fun i hi => h i (List.mem_append_left _ hi)) h₁, Is_own (fun i hi => h i (List.mem_append_right _ hi)) h₂⟩
  | .typ a, _, _, h, ⟨t₁, e, h₁⟩ => ⟨t₁, e, Is_own (w := a) h h₁⟩
  | .rcd a, _, _, h, ⟨t₁, e, h₁⟩ => ⟨t₁, e, Is_own (w := a) h h₁⟩
  | .cons _ _ _, _, _, h, ⟨t₁, t₂, e, h₁, h₂⟩ => ⟨t₁, t₂, e, Is_own (fun i hi => h i (List.mem_append_left _ hi)) h₁, Is_own (fun i hi => h i (List.mem_append_right _ hi)) h₂⟩
  | .ownA i _, _, _, h, ⟨u, e, hw, h₁⟩ => ⟨u, by rw [← h i List.mem_cons_self]; exact e, hw, Is_own (fun j hj => h j (List.mem_cons_of_mem _ hj)) h₁⟩
  | .pathA _ _ a, _, _, h, ⟨S, C, b, u, h₁, h₂, e, hw, h₃⟩ => ⟨S, C, b, u, h₁, h₂, e, hw, Is_own (w := a) h h₃⟩
  | .int, _, _, _, h | .bool, _, _, _, h | .nil, _, _, _, h | .path _ _, _, _, _, h | .bv, _, _, _, h => h

/-- A well-kinded type with unknowns below `n`. A type constructor is always known, though it may mention unknowns. -/
structure Pat (n : Nat) (U : Unks) (K : List Kind) (t : Ty) (κ : Kind) : Prop where
  wf : PWF U K t κ
  low : ∀ i ∈ t.unks, i < n
  known : κ = .con → ∀ j, t ≠ .unk j

theorem Pat.of {n : Nat} {U : Unks} {K : List Kind} {t : Ty} {κ : Kind} [h : κ.NotCon] (h₁ : PWF U K t κ) (h₂ : ∀ i ∈ t.unks, i < n) : Pat n U K t κ := ⟨h₁, h₂, fun e => absurd e h.ne⟩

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
def Means (K : List Kind) (Γ : Den) (own : Nat → Ty) (w : WTy) (θ : Nat → Ty) (t : Ty) (N : List Kind := K) : Prop :=
  w.Is K (envOf (Γ.fillIn θ)) (fun j => (own j).fillIn θ) t N

theorem Means.after {n n' : Nat} {U U' : Unks} {S : Nat → Ty} {K K' ks : List Kind} {Γ : Den} {own : Nat → Ty} (hS : IsSub n U n' U' S) (hΓ : Γ.PW U K) (hΓl : Γ.Low n)
    (ho : OwnOK n U K' ks own) (w : WTy) (θ' : Nat → Ty) (t : Ty) {N : List Kind} : Means K (Γ.fillIn S) (fun i => (own i).fillIn S) w θ' t N ↔ Means K Γ own w (Principal.after n U S θ') t N := by
  unfold Means; rw [Den.fill_after hS θ' hΓ hΓl, ho.after hS θ']

theorem Means.low {n : Nat} {U : Unks} {K K' ks : List Kind} {Γ : Den} {own : Nat → Ty} (hΓl : Γ.Low n) (ho : OwnOK n U K' ks own) {w : WTy} {θ θ₂ : Nat → Ty} {t : Ty} {N : List Kind}
    (he : ∀ i, i < n → θ i = θ₂ i) (h : Means K Γ own w θ t N) : Means K Γ own w θ₂ t N := by
  unfold Means at *; rw [Den.fill_low he hΓl, ho.low he] at h; exact h

/-- A type, and what to do next -/
def AskT.next {n : Nat} {U : Unks} {K : List Kind} {κ : Kind} {O : Shape} {o : Bool} {Q : (Nat → Ty) → Ty → Prop} {P₂ : (Nat → Ty) → Ty → Den → Prop} (a : AskT n U K κ Q o) (hl : ∀ t, Local n fun θ => P₂ θ t)
    (k : ∀ n' U' S t, n ≤ n' → IsSub n U n' U' S → PWF U' K t κ o → (∀ i ∈ t.unks, i < n') → Ask n' U' O fun θ' => P₂ (Principal.after n U S θ') (t.fillIn θ')) :
    Ask n U O fun θ g => ∃ t : Ty, t.WF K κ o ∧ Q θ t ∧ P₂ θ t g :=
  Option.bind a fun a =>
    Ask.congr (P := fun θ g => ∃ d : Den, (∃ t : Ty, d = .sm t ∧ t.WF K κ o ∧ Q θ t) ∧ P₂ θ d.ty g)
      (fun _ _ _ => ⟨fun ⟨_, ⟨t, e, h, hq⟩, h'⟩ => ⟨t, h, hq, by rw [e] at h'; exact h'⟩, fun ⟨t, h, hq, h'⟩ => ⟨_, ⟨t, rfl, h, hq⟩, h'⟩⟩) <|
    .after (P₂ := fun θ d g => P₂ θ d.ty g) (fun d => hl d.ty) a fun n' U' S d hn hS hd hlow =>
      have e : d = Den.sm d.ty ∧ PWF U' K d.ty κ o := by obtain ⟨t, rfl, h⟩ := hd; exact ⟨rfl, h⟩
      (k n' U' S d.ty hn hS e.2 (by rw [e.1] at hlow; exact hlow)).congr fun θ g _ => by rw [show (d.fillIn θ).ty = d.ty.fillIn θ by rw [e.1]; rfl]

theorem local_ex {n : Nat} {Q : (Nat → Ty) → Ty → Prop} {P : Ty → Den → Ty → Prop} (h : ∀ θ θ₂ t, (∀ i, i < n → θ i = θ₂ i) → Q θ t → Q θ₂ t) :
    Local n fun θ g => ∃ t : Ty, Q θ t ∧ P t g t := fun θ θ₂ g he ⟨t, hq, hp⟩ => ⟨t, h θ θ₂ t he hq, hp⟩

/-- A type that must not mention the parameter -/
def AskT.close {n : Nat} {U : Unks} {K : List Kind} {κ : Kind} {Q : (Nat → Ty) → Ty → Prop} (a : AskT n U K κ Q true) : AskT n U K κ Q :=
  a.map fun a => match a with
    | .no h => .no fun θ g hθ ⟨t, e, hw, hq⟩ => h θ g hθ ⟨t, e, hw.relax, hq⟩
    | .ok n' U' S d a =>
      have e : d = Den.sm d.ty ∧ PWF U' K d.ty κ true := by obtain ⟨t, rfl, h⟩ := a.out; exact ⟨rfl, h⟩
      if hu : d.ty.usesB = true then .no fun θ g hθ ⟨t, e', hw, hq⟩ => by
        obtain ⟨θ', _, _, h⟩ := a.complete θ g hθ ⟨t, e', hw.relax, hq⟩
        rw [e', e.1] at h
        have h : t = d.ty.fillIn θ' := Den.sm.inj h
        exact hw.not_uses (by rw [h]; exact uses_fill θ' (Ty.usesB_iff.mp hu))
      else
        have hp : PWF U' K d.ty κ := e.2.tighten fun h => hu (Ty.usesB_iff.mpr h)
        .ok n' U' S d ⟨a.le, a.sub, ⟨_, e.1, hp⟩, a.low, fun θ θ' hθ hθ' he => by
          obtain ⟨t, e', _, hq⟩ := a.sound θ θ' hθ hθ' he
          refine ⟨t, e', ?_, hq⟩
          rw [e.1] at e'
          have e' : d.ty.fillIn θ' = t := Den.sm.inj e'
          rw [← e']; exact fillIn_WF hθ' hp, fun θ g hθ ⟨t, e', hw, hq⟩ => a.complete θ g hθ ⟨t, e', hw.relax, hq⟩⟩

/-- A type for a place where the parameter may be mentioned -/
def AskT.open {n : Nat} {U : Unks} {K : List Kind} {κ : Kind} {Q : (Nat → Ty) → Ty → Prop} (hq : ∀ θ, Sol U θ → ∀ t, t.WF K κ true → Q θ t → t.WF K κ) (a : AskT n U K κ Q) : AskT n U K κ Q true :=
  a.map fun a => match a with
    | .no h => .no fun θ g hθ ⟨t, e, hw, h'⟩ => h θ g hθ ⟨t, e, hq θ hθ t hw h', h'⟩
    | .ok n' U' S d a => .ok n' U' S d ⟨a.le, a.sub, by obtain ⟨t, e, h⟩ := a.out; exact ⟨t, e, h.relax⟩, a.low,
        fun θ θ' hθ hθ' he => by obtain ⟨t, e, hw, h⟩ := a.sound θ θ' hθ hθ' he; exact ⟨t, e, hw.relax, h⟩,
        fun θ g hθ ⟨t, e, hw, h'⟩ => a.complete θ g hθ ⟨t, e, hq θ hθ t hw h', h'⟩⟩

/-- What a written type means, where the parameter of a constructor may be mentioned -/
def resolveO {K₀ K ks : List Kind} (hK : K₀ <+: K) : (w : WTy) → (κ : Kind) → {n : Nat} → {U : Unks} → (Γ : Den) → (own : Nat → Ty) → Γ.PW U K₀ → Γ.Low n → OwnOK n U K ks own →
    AskT n U K κ (fun θ t => Means K₀ Γ own w θ t K) true
  | .int, .ty, _, _, _, _, _, _, _ => .known .int trivial (by simp [Ty.unks]) fun _ _ _ _ => Iff.rfl
  | .bool, .ty, _, _, _, _, _, _, _ => .known .bool trivial (by simp [Ty.unks]) fun _ _ _ _ => Iff.rfl
  | .nil, .row _, _, _, _, _, _, _, _ => .known .nil trivial (by simp [Ty.unks]) fun _ _ _ _ => Iff.rfl
  | .int, .row _, _, _, _, _, _, _, _ | .int, .con, _, _, _, _, _, _, _ => .no fun _ _ t hw h => by rw [show t = _ from h] at hw; exact hw
  | .bool, .row _, _, _, _, _, _, _, _ | .bool, .con, _, _, _, _, _, _, _ => .no fun _ _ t hw h => by rw [show t = _ from h] at hw; exact hw
  | .nil, .ty, _, _, _, _, _, _, _ | .nil, .con, _, _, _, _, _, _, _ => .no fun _ _ t hw h => by rw [show t = _ from h] at hw; exact hw
  | .own i, κ, n, U, Γ, own, _, _, ho =>
    match hk : ks[i]? with
    | none =>
      have hn : own i = .nil := (ho i).elim (fun ⟨_, h, _⟩ => by rw [hk] at h; cases h) (·.2)
      match κ with
      | .ty | .con => .no fun θ _ t hw h => by rw [show t = (own i).fillIn θ from h, hn] at hw; exact hw
      | .row _ => .known .nil trivial (by simp [Ty.unks]) fun θ _ t _ => by show t = (own i).fillIn θ ↔ _; rw [hn]
    | some κ' =>
      have h : Pat n U K (own i) κ' :=
        (ho i).elim (fun ⟨_, h, h'⟩ => by rw [hk] at h; cases h; exact h') fun h => by rw [hk] at h; cases h.1
      match κ, κ' with
      | .ty, .ty | .con, .con => .known (own i) h.1.relax h.2 fun θ _ t _ => Iff.rfl
      | .ty, .con | .row _, .con => .no fun θ hθ t hw h' => by rw [show t = _ from h'] at hw; exact Kind.noConfusion (not_conO (fillIn_WF hθ h.1) hw)
      | .con, .ty | .con, .row _ => .no fun θ hθ t hw h' => by rw [show t = _ from h'] at hw; exact Kind.noConfusion (not_conO (hw.tighten (fillIn_WF hθ h.1).not_uses) (fillIn_WF hθ h.1).relax)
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
      have hq : ∀ θ t, Means K₀ Γ own (.path x ls) θ t K ↔ (u.fillIn θ).follow ls = some (.typ t) := fun θ t => by
        obtain ⟨E, h₁, h₂⟩ := Option.bind_eq_some_iff.mp he
        have hv : ((Γ.fillIn θ).get x).bind Den.view = some (u.fillIn θ) := by rw [get_fill, h₁]; simp [view_fill, h₂]
        constructor
        · rintro ⟨S, C, u', h₃, h₄, h₅⟩
          rw [env_iff.mp ⟨S, C, h₃, h₄⟩] at hv; rw [← Option.some.inj hv]; exact h₅
        · intro h; obtain ⟨S, C, h₃, h₄⟩ := (env_iff (K := K₀)).mpr hv; exact ⟨S, C, _, h₃, h₄, h⟩
      have hc : ∀ θ, Sol U θ → ∀ t, Means K₀ Γ own (.path x ls) θ t K → t.WF K .ty := fun θ hθ t h =>
        WF_prefix hK (show t.WF K₀ .ty from follow_WF ls (t := .typ t) (fillIn_WF hθ hu.1) ((hq θ t).mp h))
      match κ with
      | .ty => .open (fun θ hθ t _ h => hc θ hθ t h) <| (follow_ask (K := K) ls u (hu.1.of_prefix hK) hu.2).congr fun θ d _ => exists_congr fun t => and_congr Iff.rfl (and_congr Iff.rfl (hq θ t).symm)
      | .row _ => .no fun θ hθ t hw h => not_both₂ (hc θ hθ t h).relax hw
      | .con => .no fun θ hθ t hw h => Kind.noConfusion (not_conO (hw.tighten (hc θ hθ t h).not_uses) (hc θ hθ t h).relax)
  | .bv, .ty, _, _, _, _, _, _, _ => .known .bv rfl (by simp [Ty.unks]) fun _ _ _ _ => Iff.rfl
  | .bv, .row _, _, _, _, _, _, _, _ | .bv, .con, _, _, _, _, _, _, _ => .no fun _ _ t hw h => by rw [show t = _ from h] at hw; exact hw
  | .ownA i a, κ, n, U, Γ, own, hΓ, hΓl, ho =>
    match hk : ks[i]? with
    | none =>
      have hn : own i = .nil := (ho i).elim (fun ⟨_, h, _⟩ => by rw [hk] at h; cases h) (·.2)
      .no fun θ _ t hw ⟨u, e, _⟩ => by
        simp only [hn, fillIn] at e
        rw [e] at hw; exact Kind.noConfusion (appTy_kind (k' := .row []) hw trivial)
    | some κ' =>
      have h : Pat n U K (own i) κ' :=
        (ho i).elim (fun ⟨_, h, h'⟩ => by rw [hk] at h; cases h; exact h') fun h => by rw [hk] at h; cases h.1
      if hc : κ' = .con ∧ κ = .ty then
        have hp : PWF U K (own i) .con := by rw [← hc.1]; exact h.1
        have hw₀ : ∀ θ, Sol U θ → ((own i).fillIn θ).WF K .con := fun θ hθ => fillIn_WF hθ hp
        Ask.congr (P := fun θ d => ∃ u : Ty, u.WF K .ty true ∧ Means K₀ Γ own a θ u K ∧ d = .sm (((own i).fillIn θ).appTy u))
          (fun θ d hθ => ⟨fun ⟨u, hu, h, e⟩ => ⟨_, e, by rw [hc.2]; exact appTy_WF (hw₀ θ hθ) hu, u, rfl, hu, h⟩, fun ⟨t, e, _, u, e', hu, h⟩ => ⟨u, hu, h, by rw [e, e']⟩⟩) <|
        AskT.next (P₂ := fun θ u d => d = .sm (((own i).fillIn θ).appTy u)) (resolveO hK a .ty Γ own hΓ hΓl ho)
          (fun u θ θ₂ d he e => by dsimp only; rw [← fill_low h.2 he]; exact e) fun n₁ U₁ S₁ u _ hS hu hlow =>
        have hp₁ := sub_PWF hS hp h.2
        .pure (.sm (((own i).fillIn S₁).appTy u)) ⟨_, rfl, by rw [hc.2]; exact PWF_appTy hp₁ (fill_known (h.3 hc.1)) hu⟩
          (fun j hj => (appTy_unks hj).elim (sub_low hS h.2 j) (hlow j)) fun θ g hθ => by
            rw [← Ans.fill_after (n' := n₁) (fun i hi => (hS i hi).1) θ hp h.2, Den.fillIn, fill_appTy hθ hp₁ (fill_known (h.3 hc.1))]
      else .no fun θ hθ t hw ⟨u, e, hu, _⟩ => by
        rw [e] at hw
        have hw₀ := fillIn_WF hθ h.1
        have hκ := appTy_kind hw hw₀
        rw [hκ] at hw₀
        exact hc ⟨hκ, appTy_ty hw₀ hu hw⟩
  | .pathA x ls a, κ, n, U, Γ, own, hΓ, hΓl, ho =>
    match he : (Γ.get x).bind (Den.conV ls) with
    | none => .no fun θ _ t _ ⟨S, C, b, _, h₁, h₂, _⟩ => by
        have := env_con.mp ⟨S, C, h₁, h₂⟩
        rw [get_fill] at this
        cases hx : Γ.get x with
        | none => rw [hx] at this; cases this
        | some E =>
          rw [hx] at this he
          simp only [Option.map_some, Option.bind_some] at this he
          rw [conV_fill, he] at this; cases this
    | some b =>
      have hb : PWF U K₀ b .ty true ∧ ∀ i ∈ b.unks, i < n := by
        obtain ⟨E, h₁, h₂⟩ := Option.bind_eq_some_iff.mp he; exact conV_PW (get_PW hΓ h₁) (get_low hΓl h₁) h₂
      have hq : ∀ θ t, Means K₀ Γ own (.pathA x ls a) θ t K ↔ ∃ u : Ty, t = (b.fillIn θ).inst u ∧ u.WF K .ty true ∧ Means K₀ Γ own a θ u K := fun θ t => by
        obtain ⟨E, h₁, h₂⟩ := Option.bind_eq_some_iff.mp he
        have hv : ((Γ.fillIn θ).get x).bind (Den.conV ls) = some (b.fillIn θ) := by rw [get_fill, h₁]; simp [conV_fill, h₂]
        constructor
        · rintro ⟨S, C, b', u, h₃, h₄, h₅⟩
          rw [env_con.mp ⟨S, C, h₃, h₄⟩] at hv; cases hv; exact ⟨u, h₅⟩
        · rintro ⟨u, h⟩; obtain ⟨S, C, h₃, h₄⟩ := env_con.mpr hv; exact ⟨S, C, _, u, h₃, h₄, h⟩
      if hc : κ = .ty then
        have hp := hb.1.of_prefix hK
        Ask.congr (P := fun θ d => ∃ u : Ty, u.WF K .ty true ∧ Means K₀ Γ own a θ u K ∧ d = .sm ((b.fillIn θ).inst u))
          (fun θ d hθ => ⟨fun ⟨u, hu, h, e⟩ => ⟨_, e, by rw [hc]; exact inst_WF hu (fillIn_WF hθ hp), (hq θ _).mpr ⟨u, rfl, hu, h⟩⟩,
            fun ⟨t, e, _, h⟩ => by obtain ⟨u, e', hu, h⟩ := (hq θ t).mp h; exact ⟨u, hu, h, by rw [e, e']⟩⟩) <|
        AskT.next (P₂ := fun θ u d => d = .sm ((b.fillIn θ).inst u)) (resolveO hK a .ty Γ own hΓ hΓl ho)
          (fun u θ θ₂ d he h => by dsimp only; rw [← fill_low hb.2 he]; exact h) fun n₁ U₁ S₁ u _ hS hu hlow =>
        have hp₁ := sub_PWF hS hp hb.2
        .pure (.sm ((b.fillIn S₁).inst u)) ⟨_, rfl, by rw [hc]; exact PWF_inst hu hp₁⟩
          (fun j hj => (inst_unks hj).elim (sub_low hS hb.2 j) (hlow j)) fun θ g hθ => by
            rw [← Ans.fill_after (n' := n₁) (fun i hi => (hS i hi).1) θ hp hb.2, Den.fillIn, fill_inst hθ u hp₁]
      else .no fun θ hθ t hw h => by
        obtain ⟨u, e, hu, _⟩ := (hq θ t).mp h
        rw [e] at hw
        exact hc (appTy_ty (c := .lam (b.fillIn θ)) (fillIn_WF hθ (hb.1.of_prefix hK)) hu hw)
  | .arr a b, .row _, _, _, _, _, _, _, _ | .arr a b, .con, _, _, _, _, _, _, _ => .no fun _ _ t hw ⟨_, _, e, _⟩ => by rw [e] at hw; exact hw
  | .typ a, .row _, _, _, _, _, _, _, _ | .typ a, .con, _, _, _, _, _, _, _ => .no fun _ _ t hw ⟨_, e, _⟩ => by rw [e] at hw; exact hw
  | .rcd a, .row _, _, _, _, _, _, _, _ | .rcd a, .con, _, _, _, _, _, _, _ => .no fun _ _ t hw ⟨_, e, _⟩ => by rw [e] at hw; exact hw
  | .cons l a r, .ty, _, _, _, _, _, _, _ | .cons l a r, .con, _, _, _, _, _, _, _ => .no fun _ _ t hw ⟨t₁, t₂, e, _⟩ => by
      rw [e] at hw; cases t₂ with
      | cons m c r => by_cases h : l < m <;> simp [Ty.insert, h, WF] at hw
      | _ => simp [Ty.insert, WF] at hw
  | .arr a b, .ty, n, U, Γ, own, hΓ, hΓl, ho =>
    Ask.congr (P := fun θ d => ∃ t₁ : Ty, t₁.WF K .ty true ∧ Means K₀ Γ own a θ t₁ K ∧ ∃ t₂ : Ty, t₂.WF K .ty true ∧ Means K₀ Γ own b θ t₂ K ∧ d = .sm (.arr t₁ t₂))
      (fun θ d _ => ⟨fun ⟨t₁, w₁, h₁, t₂, w₂, h₂, e⟩ => ⟨_, e, ⟨w₁, w₂⟩, t₁, t₂, rfl, h₁, h₂⟩, fun ⟨_, e, w, t₁, t₂, e', h₁, h₂⟩ => by subst e'; exact ⟨t₁, w.1, h₁, t₂, w.2, h₂, e⟩⟩) <|
    AskT.next (P₂ := fun θ t₁ d => ∃ t₂ : Ty, t₂.WF K .ty true ∧ Means K₀ Γ own b θ t₂ K ∧ d = .sm (.arr t₁ t₂)) (resolveO hK a .ty Γ own hΓ hΓl ho)
      (fun t₁ θ θ₂ d he ⟨t₂, w₂, h₂, e⟩ => ⟨t₂, w₂, h₂.low hΓl ho he, e⟩) fun n₁ U₁ S₁ t₁ _ hS hw hlow =>
    Ask.congr (P := fun θ d => ∃ t₂ : Ty, t₂.WF K .ty true ∧ Means K₀ (Γ.fillIn S₁) (fun i => (own i).fillIn S₁) b θ t₂ K ∧ d = .sm (.arr (t₁.fillIn θ) t₂))
      (fun θ d _ => exists_congr fun t₂ => and_congr Iff.rfl (and_congr (Means.after hS hΓ hΓl ho b θ t₂) Iff.rfl)) <|
    AskT.next (P₂ := fun θ t₂ d => d = .sm (.arr (t₁.fillIn θ) t₂)) (resolveO hK b .ty _ _ (Den.sub_PW hS hΓ hΓl) (Den.sub_low hS hΓl) (ho.sub hS))
      (fun t₂ θ θ₂ d he h => by rw [h, fill_low hlow he]) fun n₂ U₂ S₂ t₂ _ hS₂ hw₂ hlow₂ =>
    .pure (.sm (.arr (t₁.fillIn S₂) t₂)) ⟨_, rfl, sub_PWF hS₂ hw hlow, hw₂⟩ (fun i hi => (List.mem_append.mp hi).elim (sub_low hS₂ hlow i) (hlow₂ i))
      fun θ g _ => by rw [← Ans.fill_after (n' := n₂) (fun i hi => (hS₂ i hi).1) θ hw hlow]; rfl
  | .typ a, .ty, n, U, Γ, own, hΓ, hΓl, ho =>
    Ask.congr (P := fun θ d => ∃ t₁ : Ty, t₁.WF K .ty true ∧ Means K₀ Γ own a θ t₁ K ∧ d = .sm (.typ t₁))
      (fun θ d _ => ⟨fun ⟨t₁, w₁, h₁, e⟩ => ⟨_, e, w₁, t₁, rfl, h₁⟩, fun ⟨_, e, w, t₁, e', h₁⟩ => by subst e'; exact ⟨t₁, w, h₁, e⟩⟩) <|
    AskT.next (P₂ := fun _ t₁ d => d = .sm (.typ t₁)) (resolveO hK a .ty Γ own hΓ hΓl ho) (fun _ _ _ _ _ h => h) fun n₁ U₁ S₁ t₁ _ _ hw hlow =>
    .pure (.sm (.typ t₁)) ⟨_, rfl, hw⟩ hlow fun _ _ _ => Iff.rfl
  | .rcd a, .ty, n, U, Γ, own, hΓ, hΓl, ho =>
    Ask.congr (P := fun θ d => ∃ t₁ : Ty, t₁.WF K (.row []) true ∧ Means K₀ Γ own a θ t₁ K ∧ d = .sm (.rcd t₁))
      (fun θ d _ => ⟨fun ⟨t₁, w₁, h₁, e⟩ => ⟨_, e, w₁, t₁, rfl, h₁⟩, fun ⟨_, e, w, t₁, e', h₁⟩ => by subst e'; exact ⟨t₁, w, h₁, e⟩⟩) <|
    AskT.next (P₂ := fun _ t₁ d => d = .sm (.rcd t₁)) (resolveO hK a (.row []) Γ own hΓ hΓl ho) (fun _ _ _ _ _ h => h) fun n₁ U₁ S₁ t₁ _ _ hw hlow =>
    .pure (.sm (.rcd t₁)) ⟨_, rfl, hw⟩ hlow fun _ _ _ => Iff.rfl
  | .cons l a r, .row ls, n, U, Γ, own, hΓ, hΓl, ho =>
    if hl : l ∈ ls then .no fun _ _ t hw ⟨t₁, t₂, e, _⟩ => by rw [e] at hw; exact (WF_of_insert hw).1 hl else
    Ask.congr (P := fun θ d => ∃ t₁ : Ty, t₁.WF K .ty true ∧ Means K₀ Γ own a θ t₁ K ∧ ∃ t₂ : Ty, t₂.WF K (.row (l :: ls)) true ∧ Means K₀ Γ own r θ t₂ K ∧ d = .sm (t₂.insert l t₁))
      (fun θ d _ => ⟨fun ⟨t₁, w₁, h₁, t₂, w₂, h₂, e⟩ => ⟨_, e, WF_insert hl w₁ w₂, t₁, t₂, rfl, h₁, h₂⟩,
        fun ⟨_, e, w, t₁, t₂, e', h₁, h₂⟩ => by subst e'; have := WF_of_insert w; exact ⟨t₁, this.2.1, h₁, t₂, this.2.2, h₂, e⟩⟩) <|
    AskT.next (P₂ := fun θ t₁ d => ∃ t₂ : Ty, t₂.WF K (.row (l :: ls)) true ∧ Means K₀ Γ own r θ t₂ K ∧ d = .sm (t₂.insert l t₁)) (resolveO hK a .ty Γ own hΓ hΓl ho)
      (fun t₁ θ θ₂ d he ⟨t₂, w₂, h₂, e⟩ => ⟨t₂, w₂, h₂.low hΓl ho he, e⟩) fun n₁ U₁ S₁ t₁ _ hS hw hlow =>
    Ask.congr (P := fun θ d => ∃ t₂ : Ty, t₂.WF K (.row (l :: ls)) true ∧ Means K₀ (Γ.fillIn S₁) (fun i => (own i).fillIn S₁) r θ t₂ K ∧ d = .sm (t₂.insert l (t₁.fillIn θ)))
      (fun θ d _ => exists_congr fun t₂ => and_congr Iff.rfl (and_congr (Means.after hS hΓ hΓl ho r θ t₂) Iff.rfl)) <|
    AskT.next (P₂ := fun θ t₂ d => d = .sm (t₂.insert l (t₁.fillIn θ))) (resolveO hK r (.row (l :: ls)) _ _ (Den.sub_PW hS hΓ hΓl) (Den.sub_low hS hΓl) (ho.sub hS))
      (fun t₂ θ θ₂ d he h => by rw [h, fill_low hlow he]) fun n₂ U₂ S₂ t₂ _ hS₂ hw₂ hlow₂ =>
    .pure (.sm (.cons l (t₁.fillIn S₂) t₂)) ⟨_, rfl, hl, sub_PWF hS₂ hw hlow, hw₂⟩ (fun i hi => (List.mem_append.mp hi).elim (sub_low hS₂ hlow i) (hlow₂ i))
      fun θ g _ => by rw [← Ans.fill_after (n' := n₂) (fun i hi => (hS₂ i hi).1) θ hw hlow]; rfl

/-- What a written type means -/
def resolve {K₀ K ks : List Kind} (hK : K₀ <+: K) (w : WTy) (κ : Kind) {n : Nat} {U : Unks} (Γ : Den) (own : Nat → Ty) (hΓ : Γ.PW U K₀) (hΓl : Γ.Low n) (ho : OwnOK n U K ks own) :
    AskT n U K κ (fun θ t => Means K₀ Γ own w θ t K) := (resolveO hK w κ Γ own hΓ hΓl ho).close

end OneML.Principal
