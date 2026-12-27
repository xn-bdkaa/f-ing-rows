import OneML.InferSelf

/-!
# Calls of functors (for `OneML/Infer.lean`)

`AskR`: a question that also asks which abstract types a program makes. `focus`: solve a question apart from unknowns that it does not mention. `rescope`: after a call, unknowns
that may mention the parameters of the functor become unknowns that may not; what the parameters stand for is filled in.
-/

namespace OneML.Principal

open Ty

/-! ## Questions with new abstract types -/

abbrev ShapeR := List Kind → Shape
abbrev QuestR := (Nat → Ty) → List Kind → Den → Prop

structure Found (n : Nat) (U : Unks) (O : ShapeR) (Q : QuestR) where
  ns : List Kind
  ans : Ans n U (O ns) fun θ d => Q θ ns d
  uniq : ∀ θ ns' d, Sol U θ → Q θ ns' d → ns' = ns

abbrev AskR (n : Nat) (U : Unks) (O : ShapeR) (Q : QuestR) := Option (Found n U O Q)

abbrev LocalR (n : Nat) (Q : QuestR) : Prop := ∀ θ θ₂ ns g, (∀ i, i < n → θ i = θ₂ i) → Q θ ns g → Q θ₂ ns g

namespace AskR

variable {n : Nat} {U : Unks} {O : ShapeR}

def congr {Q Q' : QuestR} (h : ∀ θ ns d, Sol U θ → (Q θ ns d ↔ Q' θ ns d)) (r : AskR n U O Q) : AskR n U O Q' :=
  r.map fun r => ⟨r.ns, r.ans.congr fun θ d hθ => h θ _ d hθ, fun θ ns' d hθ h' => r.uniq θ ns' d hθ ((h θ ns' d hθ).mpr h')⟩

def no {Q : QuestR} (h : ∀ θ ns d, Sol U θ → ¬ Q θ ns d) : AskR n U O Q := some ⟨[], .no fun θ d hθ => h θ _ d hθ, fun θ ns d hθ h' => absurd h' (h θ ns d hθ)⟩

/-- The abstract types are known. -/
def const (ns₀ : List Kind) {P : (Nat → Ty) → Den → Prop} (a : Ask n U (O ns₀) P) : AskR n U O fun θ ns d => ns = ns₀ ∧ P θ d :=
  a.map fun a => ⟨ns₀, a.congr fun _ _ _ => ⟨fun h => ⟨rfl, h⟩, (·.2)⟩, fun _ _ _ _ h => h.1⟩

/-- After an answer -/
def after {O₀ : Shape} {P : (Nat → Ty) → Den → Prop} {P₂ : (Nat → Ty) → Den → List Kind → Den → Prop} (hl : ∀ d, LocalR n fun θ => P₂ θ d) :
    Ans n U O₀ P → (∀ n' U' S d, n ≤ n' → IsSub n U n' U' S → O₀ U' n' d → d.Low n' → AskR n' U' O fun θ' => P₂ (Principal.after n U S θ') (d.fillIn θ')) →
      AskR n U O fun θ ns g => ∃ d, P θ d ∧ P₂ θ d ns g
  | .no a, _ => .no fun θ _ _ hθ ⟨d, h, _⟩ => a θ d hθ h
  | .ok n₁ U₁ S₁ ts a, k => (k n₁ U₁ S₁ ts a.le a.sub a.out a.low).map fun r =>
      ⟨r.ns, .combine (P₂ := fun θ d g => P₂ θ d r.ns g) (fun d θ θ₂ g he h => hl d θ θ₂ r.ns g he h) a r.ans, fun θ ns' g hθ ⟨d, h₁, h₂⟩ => by
        obtain ⟨θ', h₃, h₄, rfl⟩ := a.complete θ d hθ h₁
        exact r.uniq θ' ns' g h₃ (hl _ θ _ _ g (fun i hi => by rw [after_eq i hi]; exact h₄ i hi) h₂)⟩

/-- After another such question -/
def andThen {O₁ : ShapeR} {Q : QuestR} {P₂ : (Nat → Ty) → List Kind → Den → List Kind → Den → Prop} (r : AskR n U O₁ Q) (hl : ∀ ms d, LocalR n fun θ => P₂ θ ms d)
    (k : ∀ ms n' U' S d, n ≤ n' → IsSub n U n' U' S → O₁ ms U' n' d → d.Low n' → AskR n' U' O fun θ' => P₂ (Principal.after n U S θ') ms (d.fillIn θ')) :
    AskR n U O fun θ ns g => ∃ ms d, Q θ ms d ∧ P₂ θ ms d ns g :=
  Option.bind r fun r =>
    AskR.congr (Q := fun θ ns g => ∃ d, Q θ r.ns d ∧ P₂ θ r.ns d ns g) (fun θ ns g hθ => ⟨fun ⟨d, h⟩ => ⟨_, d, h⟩, fun ⟨ms, d, h, h'⟩ => by cases r.uniq θ ms d hθ h; exact ⟨d, h, h'⟩⟩) <|
    after (P₂ := fun θ d => P₂ θ r.ns d) (hl r.ns) r.ans (k r.ns)

/-- The same, where the abstract types do not matter any more -/
def thenA {O' : Shape} {O₁ : ShapeR} {Q : QuestR} {P₂ : (Nat → Ty) → List Kind → Den → Den → Prop} (r : AskR n U O₁ Q) (hl : ∀ ms d, Local n fun θ => P₂ θ ms d)
    (k : ∀ ms n' U' S d, n ≤ n' → IsSub n U n' U' S → O₁ ms U' n' d → d.Low n' → Ask n' U' O' fun θ' => P₂ (Principal.after n U S θ') ms (d.fillIn θ')) :
    Ask n U O' fun θ g => ∃ ms d, Q θ ms d ∧ P₂ θ ms d g :=
  Option.bind r fun r =>
    Ask.congr (P := fun θ g => ∃ d, Q θ r.ns d ∧ P₂ θ r.ns d g) (fun θ g hθ => ⟨fun ⟨d, h⟩ => ⟨_, d, h⟩, fun ⟨ms, d, h, h'⟩ => by cases r.uniq θ ms d hθ h; exact ⟨d, h, h'⟩⟩) <|
    .after (P₂ := fun θ d => P₂ θ r.ns d) (hl r.ns) r.ans (k r.ns)

def list {K ks : List Kind} {Q : (Nat → Ty) → List Ty → Prop} {P₂ : (Nat → Ty) → List Ty → List Kind → Den → Prop}
    (a : Ask n U (ListShape K ks) fun θ g => ∃ L, WFs K L ks ∧ Q θ L ∧ g = encL L) (hl : ∀ L, LocalR n fun θ => P₂ θ L)
    (k : ∀ n' U' S L, n ≤ n' → IsSub n U n' U' S → Pats n' U' K L ks → AskR n' U' O fun θ' => P₂ (Principal.after n U S θ') (L.map (fillIn θ'))) :
    AskR n U O fun θ ns g => ∃ L, WFs K L ks ∧ Q θ L ∧ P₂ θ L ns g :=
  Option.bind a fun a =>
    AskR.congr (Q := fun θ ns g => ∃ d : Den, (∃ L, WFs K L ks ∧ Q θ L ∧ d = encL L) ∧ P₂ θ (decL d) ns g)
      (fun _ _ _ _ => ⟨fun ⟨_, ⟨L, h, hq, e⟩, h'⟩ => ⟨L, h, hq, by rw [e, dec_enc] at h'; exact h'⟩, fun ⟨L, h, hq, h'⟩ => ⟨_, ⟨L, h, hq, rfl⟩, by rw [dec_enc]; exact h'⟩⟩) <|
    after (P₂ := fun θ d => P₂ θ (decL d)) (fun d => hl _) a fun n' U' S d hn hS hd _ =>
      have e : d = encL (decL d) ∧ Pats n' U' K (decL d) ks := by obtain ⟨L, rfl, h⟩ := hd; rw [dec_enc]; exact ⟨rfl, h⟩
      (k n' U' S (decL d) hn hS e.2).congr fun θ _ g _ => by rw [e.1, encL_fill, dec_enc, dec_enc]

def down {P₂ : (Nat → Ty) → Den → List Kind → Den → Prop} {K K' : List Kind} (d : Den) (hK : K <+: K') (hd : d.PW U K') (hld : d.Low n) (hl : ∀ d, LocalR n fun θ => P₂ θ d)
    (k : ∀ n' U' S d', n ≤ n' → IsSub n U n' U' S → Den.PW U' K d' → d'.Low n' → AskR n' U' O fun θ' => P₂ (Principal.after n U S θ') (d'.fillIn θ')) :
    AskR n U O fun θ ns g => (d.fillIn θ).WF K ∧ P₂ θ (d.fillIn θ) ns g :=
  .congr (Q := fun θ ns g => ∃ d₀, (d₀ = d.fillIn θ ∧ d₀.WF K) ∧ P₂ θ d₀ ns g)
    (fun θ ns g _ => ⟨fun ⟨_, ⟨e, h₁⟩, h₂⟩ => by rw [← e]; exact ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨_, ⟨rfl, h₁⟩, h₂⟩⟩) <|
    .after hl (Principal.down d hK hd hld) fun n' U' S d' hn hS hd' hlow => k n' U' S d' hn hS hd' hlow

end AskR

/-! ## Changing what is known about unknowns that do not occur -/

theorem PWF.change {U U' : Unks} {K : List Kind} : ∀ {t : Ty} {κ : Kind} {o : Bool}, PWF U K t κ o → (∀ i ∈ t.unks, U' i = U i) → PWF U' K t κ o
  | .int, .ty, _, _, _ | .bool, .ty, _, _, _ | .nil, .row _, _, _, _ => trivial
  | .con _, .ty, _, h, _ | .con _, .con, _, h, _ | .bv, .ty, _, h, _ => h
  | .con _, .row _, _, h, _ => h
  | .unk i, κ, _, h', hl => by show (U' i).1 <+: K ∧ κ.Le (U' i).2; rw [hl i (List.mem_singleton.mpr rfl)]; exact h'
  | .arr _ _, .ty, _, h', hl => ⟨h'.1.change fun i hi => hl i (List.mem_append_left _ hi), h'.2.change fun i hi => hl i (List.mem_append_right _ hi)⟩
  | .typ a, .ty, _, h', hl => PWF.change (t := a) (κ := .ty) h' hl
  | .rcd a, .ty, _, h', hl => PWF.change (t := a) (κ := .row []) h' hl
  | .cons _ _ _, .row _, _, h', hl => ⟨h'.1, h'.2.1.change fun i hi => hl i (List.mem_append_left _ hi), h'.2.2.change fun i hi => hl i (List.mem_append_right _ hi)⟩
  | .app _ _, .ty, _, h', hl => ⟨h'.1, h'.2.change hl⟩
  | .lam a, .con, _, h', hl => PWF.change (t := a) (κ := .ty) h' hl

theorem Den.PW.change {U U' : Unks} {K : List Kind} : ∀ {d : Den}, d.PW U K → (∀ i ∈ d.unks, U' i = U i) → d.PW U' K
  | .sm t, h, hl => PWF.change (t := t) (κ := .ty) h hl
  | .mod _ _, h, hl => ⟨h.1.change fun i hi => hl i (List.mem_append_left _ hi), h.2.change fun i hi => hl i (List.mem_append_right _ hi)⟩
  | .fct _ _ Γ, h, hl => ⟨h.1, PW.change (d := Γ) h.2 hl⟩
  | .poly _ _ _, h, hl => ⟨h.1.change fun i hi => hl i (List.mem_append_left _ hi), h.2.change fun i hi => hl i (List.mem_append_right _ hi)⟩
  | .nil, _, _ => trivial
  | .bind _ _, h, hl => ⟨h.1.change fun i hi => hl i (List.mem_append_left _ hi), h.2.change fun i hi => hl i (List.mem_append_right _ hi)⟩
  | .field _ _ _, h, hl => ⟨h.1, h.2.1.change fun i hi => hl i (List.mem_append_left _ hi), h.2.2.change fun i hi => hl i (List.mem_append_right _ hi)⟩

theorem Den.fill_congr {S S' : Nat → Ty} : ∀ {d : Den}, (∀ i ∈ d.unks, S i = S' i) → d.fillIn S = d.fillIn S'
  | .sm t, h => by simp only [fillIn, Ty.fill_congr (t := t) h]
  | .mod _ _, h => by simp only [fillIn]; rw [Ty.fill_congr fun i hi => h i (List.mem_append_left _ hi), fill_congr fun i hi => h i (List.mem_append_right _ hi)]
  | .fct _ _ Γ, h => by simp only [fillIn, fill_congr (d := Γ) h]
  | .poly _ _ _, h => by simp only [fillIn]; rw [fill_congr fun i hi => h i (List.mem_append_left _ hi), fill_congr fun i hi => h i (List.mem_append_right _ hi)]
  | .nil, _ => rfl
  | .bind _ _, h => by simp only [fillIn]; rw [fill_congr fun i hi => h i (List.mem_append_left _ hi), fill_congr fun i hi => h i (List.mem_append_right _ hi)]
  | .field _ _ _, h => by simp only [fillIn]; rw [fill_congr fun i hi => h i (List.mem_append_left _ hi), fill_congr fun i hi => h i (List.mem_append_right _ hi)]

/-! ## Solving apart -/

section
variable {n : Nat} {U : Unks}

/-- Only what is known about unknowns with a scope inside `K` -/
def inside (U : Unks) (K : List Kind) (i : Nat) : List Kind × Kind := if (U i).1 <+: K then U i else ([], .ty)

theorem inside_flat (U : Unks) (K : List Kind) (i : Nat) : (inside U K i).1 <+: K := by
  unfold inside; split
  · assumption
  · exact List.nil_prefix

/-- The unknowns below `n` with other scopes -/
def outside (n : Nat) (U : Unks) (K : List Kind) : List Nat := (List.range n).filter fun i => ¬ (U i).1 <+: K

theorem mem_outside {K : List Kind} {i : Nat} : i ∈ outside n U K ↔ i < n ∧ ¬ (U i).1 <+: K := by simp [outside]

/-- A question about unknowns with a scope inside `K` can be answered without knowing about the others. -/
def focus {O : Shape} (K : List Kind) {P : (Nat → Ty) → Den → Prop} (hO : ∀ U U' n n' d, n ≤ n' → O U n d → d.Low n → (∀ i, i < n → U' i = U i) → O U' n' d)
    (hP : ∀ θ θ₂ g, (∀ i, i < n → (U i).1 <+: K → θ i = θ₂ i) → P θ g → P θ₂ g) : Ans n (inside U K) O P → Ans n U O P
  | .no a => .no fun θ g hθ h => a (fun i => if (U i).1 <+: K then θ i else .int) g (fun i => by
      unfold inside; by_cases h : (U i).1 <+: K
      · simp only [h, ite_true]; exact hθ i
      · simp only [h, ite_false]; trivial) (hP θ _ g (fun i _ h => by simp [h]) h)
  | .ok n' U' S d a =>
    -- the others get new numbers
    let B := outside n U K
    let at_ : Nat → Nat := fun j => B[j]?.getD 0
    let V : Unks := fun i => if i < n' then U' i else U (at_ (i - n'))
    let T : Nat → Ty := fun i => if (U i).1 <+: K then S i else .unk (n' + B.idxOf i)
    have hB : ∀ i, i < n → ¬ (U i).1 <+: K → B.idxOf i < B.length ∧ at_ (B.idxOf i) = i := fun i hi h => by
      have hm : i ∈ B := mem_outside.mpr ⟨hi, h⟩
      have hl := List.idxOf_lt_length_of_mem hm
      exact ⟨hl, by simp only [at_]; rw [List.getElem?_eq_getElem hl, List.getElem_idxOf]; rfl⟩
    have hV : ∀ i, i < n' → V i = U' i := fun i h => by simp [V, h]
    have hV' : ∀ i, i < n → ¬ (U i).1 <+: K → V (n' + B.idxOf i) = U i := fun i hi h => by
      simp only [V, show ¬ n' + B.idxOf i < n' by omega, ite_false, Nat.add_sub_cancel_left]; rw [(hB i hi h).2]
    have hin : ∀ i, (U i).1 <+: K → inside U K i = U i := fun i h => by simp [inside, h]
    .ok (n' + B.length) V T d ⟨Nat.le_trans a.le (Nat.le_add_right _ _), fun i hi => by
        by_cases h : (U i).1 <+: K
        · simp only [T, h, ite_true]
          have := a.sub i hi
          rw [hin i h] at this
          exact ⟨this.1.change fun k hk => hV k (this.2 k hk), fun k hk => Nat.lt_of_lt_of_le (this.2 k hk) (Nat.le_add_right _ _)⟩
        · simp only [T, h, ite_false]
          exact ⟨by show (V (n' + B.idxOf i)).1 <+: _ ∧ Kind.Le _ (V (n' + B.idxOf i)).2; rw [hV' i hi h]; exact ⟨List.prefix_refl _, Le_refl _⟩, fun k hk => by
            rw [List.mem_singleton.mp hk]; have := (hB i hi h).1; omega⟩,
      hO U' V n' _ d (Nat.le_add_right _ _) a.out a.low hV, Den.low_iff.mpr fun i hi => Nat.lt_of_lt_of_le (Den.low_iff.mp a.low i hi) (Nat.le_add_right _ _),
      fun θ θ' hθ hθ' he => by
        -- below `n'`, `θ'` solves the answer; above, anything
        let θ₁ : Nat → Ty := fun i => if i < n' then θ' i else (U' i).2.some
        have h₁ : Sol U' θ₁ := fun i => by
          by_cases h : i < n'
          · simp only [θ₁, h, ite_true]; have := hθ' i; rwa [hV i h] at this
          · simp only [θ₁, h, ite_false]; exact some_WF _ _
        have hlow : ∀ i, i < n' → θ₁ i = θ' i := fun i h => by simp [θ₁, h]
        let θ₂ : Nat → Ty := fun i => if i < n then (S i).fillIn θ₁ else (inside U K i).2.some
        have h₂ : Sol (inside U K) θ₂ := fun i => by
          by_cases h : i < n
          · simp only [θ₂, h, ite_true]; exact fillIn_WF h₁ (a.sub i h).1
          · simp only [θ₂, h, ite_false]; exact some_WF _ _
        have := a.sound θ₂ θ₁ h₂ h₁ fun i hi => by simp [θ₂, hi]
        rw [Den.fill_low hlow a.low] at this
        refine hP _ _ _ (fun i hi h => ?_) this
        rw [he i hi]; simp only [θ₂, T, hi, h, ite_true]; exact fill_low (a.sub i hi).2 hlow,
      fun θ g hθ h => by
        obtain ⟨θ', h₁, h₂, h₃⟩ := a.complete (fun i => if (U i).1 <+: K then θ i else .int) g (fun i => by
          unfold inside; by_cases h : (U i).1 <+: K
          · simp only [h, ite_true]; exact hθ i
          · simp only [h, ite_false]; trivial) (hP θ _ g (fun i _ h => by simp [h]) h)
        let θ'' : Nat → Ty := fun i => if i < n' then θ' i else θ (at_ (i - n'))
        have hlow : ∀ i, i < n' → θ' i = θ'' i := fun i h => by simp [θ'', h]
        refine ⟨θ'', fun i => ?_, fun i hi => ?_, by rw [h₃]; exact Den.fill_low hlow a.low⟩
        · by_cases h : i < n'
          · simp only [θ'', V, h, ite_true]; exact h₁ i
          · simp only [θ'', V, h, ite_false]; exact hθ _
        · by_cases h : (U i).1 <+: K
          · have := h₂ i hi; simp only [h, ite_true] at this
            simp only [T, h, ite_true]; rw [this]; exact fill_low (a.sub i hi).2 hlow
          · simp only [T, h, ite_false, Ty.fillIn, θ'', show ¬ n' + B.idxOf i < n' by omega, Nat.add_sub_cancel_left]; rw [(hB i hi h).2]⟩

end

/-! ## Changing scopes -/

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

theorem subst_unks {s : Nat → Ty} {i : Nat} : ∀ {t : Ty}, i ∈ (t.subst s).unks → i ∈ t.unks ∨ ∃ j, i ∈ (s j).unks
  | .con j, h => .inr ⟨j, h⟩
  | .unk _, h => .inl h
  | .arr _ _, h => (List.mem_append.mp h).elim (fun h => (subst_unks h).imp (List.mem_append_left _) id) fun h => (subst_unks h).imp (List.mem_append_right _) id
  | .typ a, h => subst_unks (t := a) h
  | .rcd a, h => subst_unks (t := a) h
  | .lam a, h => subst_unks (t := a) h
  | .app c a, h => (appTy_unks h).elim (fun h => .inr ⟨c, h⟩) (subst_unks (t := a))
  | .cons _ _ _, h => (unks_insert.mp h).elim (fun h => (subst_unks h).imp (List.mem_append_left _) id) fun h => (subst_unks h).imp (List.mem_append_right _) id
  | .int, h | .bool, h | .nil, h | .bv, h => by simp [Ty.subst, Ty.unks] at h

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

/-- Constants are replaced by patterns, unknowns stay but have other scopes. -/
structure Rescope (U U' : Unks) (K K' : List Kind) (σ : Nat → Ty) : Prop where
  con : ∀ i κ, K[i]? = some κ → PWF U' K' (σ i) κ
  /-- A type constructor is always known. -/
  known : ∀ i, K[i]? = some .con → ∀ j, σ i ≠ .unk j
  unk : ∀ i, (U i).1 <+: K → (U' i).1 <+: K' ∧ (U' i).2 = (U i).2

section
variable {U U' : Unks} {K K' : List Kind} {σ : Nat → Ty}

theorem Rescope.pwf (h : Rescope U U' K K' σ) : ∀ {t : Ty} {κ : Kind} {o : Bool}, PWF U K t κ o → PWF U' K' (t.subst σ) κ o
  | .int, .ty, _, _ | .bool, .ty, _, _ | .nil, .row _, _, _ => trivial
  | .con i, .ty, _, h' | .con i, .con, _, h' => (h.con i _ h').relax
  | .con i, .row _, _, ⟨_, h₁, h₂⟩ => ((h.con i _ h₁).mono_row h₂).relax
  | .unk i, κ, _, h' => ⟨(h.unk i h'.1).1, by rw [(h.unk i h'.1).2]; exact h'.2⟩
  | .arr _ _, .ty, _, h' => ⟨h.pwf h'.1, h.pwf h'.2⟩
  | .typ a, .ty, _, h' => h.pwf (t := a) (κ := .ty) h'
  | .rcd a, .ty, _, h' => h.pwf (t := a) (κ := .row []) h'
  | .cons _ _ _, .row _, _, h' => PWF_insert h'.1 (h.pwf h'.2.1) (h.pwf h'.2.2)
  | .app c _, .ty, _, h' => PWF_appTy (h.con c _ h'.1) (h.known c h'.1) (h.pwf h'.2)
  | .lam a, .con, _, h' => h.pwf (t := a) (κ := .ty) h'
  | .bv, .ty, _, h' => h'

/-- `θ` before, `θ'` after, and what the constants stand for in the end -/
theorem Rescope.fill (h : Rescope U U' K K' σ) {θ θ' τ : Nat → Ty} (hθ : Sol U θ) (hθ' : Sol U' θ') (hc : ∀ i κ, K[i]? = some κ → (σ i).fillIn θ' = τ i)
    (hu : ∀ i, (U i).1 <+: K → (θ i).subst τ = θ' i) : ∀ {t : Ty} {κ : Kind} {o : Bool}, PWF U K t κ o → (t.subst σ).fillIn θ' = (t.fillIn θ).subst τ
  | .int, _, _, _ | .bool, _, _, _ | .nil, _, _, _ | .bv, _, _, _ => rfl
  | .con i, .ty, _, h' | .con i, .con, _, h' => hc i _ h'
  | .con i, .row _, _, ⟨_, h₁, _⟩ => hc i _ h₁
  | .unk i, _, _, h' => (hu i h'.1).symm
  | .arr _ _, .ty, _, h' => by simp only [Ty.subst, Ty.fillIn, h.fill hθ hθ' hc hu h'.1, h.fill hθ hθ' hc hu h'.2]
  | .typ a, .ty, _, h' => by simp only [Ty.subst, Ty.fillIn, h.fill hθ hθ' hc hu (t := a) (κ := .ty) h']
  | .rcd a, .ty, _, h' => by simp only [Ty.subst, Ty.fillIn, h.fill hθ hθ' hc hu (t := a) (κ := .row []) h']
  | .app c a, .ty, _, h' => by
    simp only [Ty.subst, Ty.fillIn]
    rw [fill_appTy hθ' (h.con c _ h'.1) (h.known c h'.1), hc c _ h'.1, h.fill hθ hθ' hc hu h'.2]
  | .lam a, .con, _, h' => by simp only [Ty.subst, Ty.fillIn, h.fill hθ hθ' hc hu (t := a) (κ := .ty) h']
  | .cons l a r, .row ls, _, h' => by
    simp only [Ty.subst, Ty.fillIn]
    rw [insert_fill h'.1 (h.pwf h'.2.1) (h.pwf h'.2.2), h.fill hθ hθ' hc hu h'.2.1, h.fill hθ hθ' hc hu h'.2.2, insert_subst τ (look_of_WF (fillIn_WF hθ h'.2.2) List.mem_cons_self)]

theorem Rescope.pw (h : Rescope U U' K K' σ) : ∀ {d : Den}, d.PW U K → (d.subst σ).PW U' K'
  | .sm t, h' => h.pwf (t := t) (κ := .ty) h'
  | .mod _ _, h' => ⟨by rw [Den.subst_labels]; exact h.pwf h'.1, h.pw h'.2⟩
  | .fct _ _ Γ, h' => ⟨h'.1, h.pw (d := Γ) h'.2⟩
  | .poly _ _ _, h' => ⟨h.pw h'.1, h.pw h'.2⟩
  | .nil, _ => trivial
  | .bind _ _, h' => ⟨h.pw h'.1, h.pw h'.2⟩
  | .field _ _ _, h' => ⟨by rw [Den.subst_labels]; exact h'.1, h.pw h'.2.1, h.pw h'.2.2⟩

theorem Rescope.fillD (h : Rescope U U' K K' σ) {θ θ' τ : Nat → Ty} (hθ : Sol U θ) (hθ' : Sol U' θ') (hc : ∀ i κ, K[i]? = some κ → (σ i).fillIn θ' = τ i)
    (hu : ∀ i, (U i).1 <+: K → (θ i).subst τ = θ' i) : ∀ {d : Den}, d.PW U K → (d.subst σ).fillIn θ' = (d.fillIn θ).subst τ
  | .sm t, h' => by simp only [Den.subst, Den.fillIn, h.fill hθ hθ' hc hu (t := t) (κ := .ty) h']
  | .mod _ _, h' => by simp only [Den.subst, Den.fillIn, h.fill hθ hθ' hc hu h'.1, h.fillD hθ hθ' hc hu h'.2]
  | .fct _ _ Γ, h' => by simp only [Den.subst, Den.fillIn, h.fillD hθ hθ' hc hu (d := Γ) h'.2]
  | .poly _ _ _, h' => by simp only [Den.subst, Den.fillIn, h.fillD hθ hθ' hc hu h'.1, h.fillD hθ hθ' hc hu h'.2]
  | .nil, _ => rfl
  | .bind _ _, h' => by simp only [Den.subst, Den.fillIn, h.fillD hθ hθ' hc hu h'.1, h.fillD hθ hθ' hc hu h'.2]
  | .field _ _ _, h' => by simp only [Den.subst, Den.fillIn, h.fillD hθ hθ' hc hu h'.2.1, h.fillD hθ hθ' hc hu h'.2.2]

end

theorem substD_low {n : Nat} {s : Nat → Ty} (hs : ∀ j, ∀ i ∈ (s j).unks, i < n) : ∀ {d : Den}, d.Low n → (d.subst s).Low n
  | .sm _, h => fun i hi => (subst_unks hi).elim (h i) fun ⟨j, h⟩ => hs j i h
  | .mod _ _, h => ⟨fun i hi => (subst_unks hi).elim (h.1 i) fun ⟨j, h⟩ => hs j i h, substD_low hs h.2⟩
  | .fct _ _ Γ, h => substD_low (d := Γ) hs h
  | .poly _ _ _, h => ⟨substD_low hs h.1, substD_low hs h.2⟩
  | .nil, _ => trivial
  | .bind _ _, h => ⟨substD_low hs h.1, substD_low hs h.2⟩
  | .field _ _ _, h => ⟨substD_low hs h.1, substD_low hs h.2⟩

/-! ## Scopes of a functor's body, seen from the call -/

section
variable {K ps ns : List Kind}

/-- Cut the parameters out of a scope. -/
def cut (K ps K₁ : List Kind) : List Kind := if K₁ <+: K then K₁ else K ++ K₁.drop (K.length + ps.length)

theorem cut_cases {K₁ : List Kind} (h : K₁ <+: K ++ ps ++ ns) :
    (K₁ <+: K ∧ cut K ps K₁ = K₁) ∨ (∃ ps₀, ps₀ <+: ps ∧ K₁ = K ++ ps₀ ∧ cut K ps K₁ = K) ∨ ∃ ns₀, ns₀ <+: ns ∧ K₁ = K ++ ps ++ ns₀ ∧ cut K ps K₁ = K ++ ns₀ := by
  by_cases h₁ : K₁ <+: K
  · exact .inl ⟨h₁, by simp [cut, h₁]⟩
  right
  have hc : cut K ps K₁ = K ++ K₁.drop (K.length + ps.length) := by simp [cut, h₁]
  rcases Nat.le_total K₁.length (K ++ ps).length with hl | hl
  · left
    have h₂ : K₁ <+: K ++ ps := List.prefix_of_prefix_length_le h (List.prefix_append _ _) hl
    have h₃ : K <+: K₁ := by
      rcases Nat.le_total K₁.length K.length with hl' | hl'
      · exact absurd (List.prefix_of_prefix_length_le h₂ (List.prefix_append _ _) hl') h₁
      · exact List.prefix_of_prefix_length_le (List.prefix_append _ _) h₂ hl'
    obtain ⟨ps₀, rfl⟩ := h₃
    exact ⟨ps₀, (List.prefix_append_right_inj K).mp h₂, rfl, by rw [hc, List.drop_eq_nil_of_le (by simpa using hl)]; simp⟩
  · right
    obtain ⟨ns₀, rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append (K ++ ps) ns) h hl
    exact ⟨ns₀, (List.prefix_append_right_inj (K ++ ps)).mp h, rfl, by rw [hc, ← List.length_append, List.drop_left]⟩

/-- The other way: make room for the parameters. -/
def room (k m : Nat) (i : Nat) : Ty := if i < k then .con i else .con (i + m)

theorem fill_repl {own : Nat → Ty} (ho : ∀ i κ, ps[i]? = some κ → (own i).WF K κ) {ns₀ : List Kind} : Repl (K ++ ps ++ ns₀) (K ++ ns₀) (fill K.length ps.length own) := fun i κ hi => by
  unfold fill
  split
  · next h => rw [List.append_assoc, List.getElem?_append_left h] at hi; exact con_WF (by rw [List.getElem?_append_left h]; exact hi)
  · next h =>
    split
    · next h' =>
      rw [List.getElem?_append_left (by simpa using h'), List.getElem?_append_right (by omega)] at hi
      exact (ho _ _ hi).weaken _
    · next h' =>
      rw [List.getElem?_append_right (by simp; omega)] at hi
      refine con_WF ?_
      rw [List.getElem?_append_right (by omega)]
      rw [← hi]; congr 1; simp; omega

theorem room_repl {ns₀ : List Kind} : Repl (K ++ ns₀) (K ++ ps ++ ns₀) (room K.length ps.length) := fun i κ hi => by
  unfold room
  split
  · next h => rw [List.getElem?_append_left h] at hi; exact con_WF (by rw [List.append_assoc, List.getElem?_append_left h]; exact hi)
  · next h =>
    rw [List.getElem?_append_right (by omega)] at hi
    refine con_WF ?_
    rw [List.getElem?_append_right (by simp; omega), ← hi]; congr 1; simp; omega

theorem fill_room {own : Nat → Ty} (ho : ∀ i κ, ps[i]? = some κ → (own i).WF K κ) {ns₀ : List Kind} {t : Ty} {κ : Kind} (h : t.WF (K ++ ns₀) κ) : (t.subst (room K.length ps.length)).subst (fill K.length ps.length own) = t := by
  rw [Ty.subst_subst (room_repl (ps := ps)) (fill_repl ho) h]
  refine Ty.subst_id (fun i _ => ?_) h
  unfold room; split
  · next h => simp [Ty.subst, fill, h]
  · next h => simp only [Ty.subst, fill, show ¬ i + ps.length < K.length by omega, show ¬ i + ps.length < K.length + ps.length by omega, ite_false]; congr 1; omega

theorem fill_old {own : Nat → Ty} {t : Ty} {κ : Kind} (h : t.WF K κ) : t.subst (fill K.length ps.length own) = t := Ty.subst_id (fun i hi => by simp [fill, hi]) h

end

def Den.fstL : Den → List Ty
  | .bind d _ => decL d
  | _ => []
def Den.sndD : Den → Den
  | .bind _ b => b
  | _ => .nil

/-- A body with types for the parameters -/
abbrev BodyShape (K ps : List Kind) : ShapeR := fun ns U n d => ∃ L b, d = .bind (encL L) b ∧ Pats n U K L ps ∧ b.PW U (K ++ ps ++ ns)

theorem unks_encL {L : List Ty} {i : Nat} : i ∈ (encL L).unks ↔ ∃ t ∈ L, i ∈ t.unks := by
  induction L with
  | nil => simp [encL, Den.unks]
  | cons t L ih => simp [encL, Den.unks, ih]

theorem Pats.scope {n : Nat} {U : Unks} {K : List Kind} : ∀ {L : List Ty} {ks : List Kind}, Pats n U K L ks → ∀ i, ∀ j ∈ (ownL L i).unks, (U j).1 <+: K ∧ j < n
  | [], _, _, i, j, h => by simp [ownL, Ty.unks] at h
  | t :: L, κ :: ks, hp, 0, j, h => ⟨(unk_info hp.1.1 h).1, hp.1.2 j h⟩
  | t :: L, κ :: ks, hp, i + 1, j, h => Pats.scope (L := L) hp.2 i j (by simpa [ownL] using h)
  | _ :: _, [], hp, _, _, _ => hp.elim

section
variable {n : Nat} {U : Unks} {K ps ns : List Kind}

/-- The result of a call, from the answer about the body -/
def rescope {P : (Nat → Ty) → Den → Prop} (hU : ∀ i, i < n → (U i).1 <+: K) :
    Ans n U (BodyShape K ps ns) P → Ans n U (DenShape (K ++ ns)) fun θ g => ∃ L b, P θ (.bind (encL L) b) ∧ g = b.subst (fill K.length ps.length (ownL L))
  | .no a => .no fun θ g hθ ⟨L, b, h, _⟩ => a θ _ hθ h
  | .ok n' U' S d a =>
    let L := d.fstL
    let b := d.sndD
    have hd : d = .bind (encL L) b ∧ Pats n' U' K L ps ∧ b.PW U' (K ++ ps ++ ns) := by
      obtain ⟨L₀, b₀, e, h₁, h₂⟩ := a.out
      have eL : L = L₀ := by simp only [L]; rw [e]; exact dec_enc L₀
      have eb : b = b₀ := by simp only [b]; rw [e]; rfl
      rw [eL, eb]; exact ⟨e, h₁, h₂⟩
    let V : Unks := fun i => if (U' i).1 <+: K ++ ps ++ ns then (cut K ps (U' i).1, (U' i).2) else ([], .ty)
    let σ := fill K.length ps.length (ownL L)
    have hsmall : ∀ i, (U' i).1 <+: K → V i = U' i := fun i h => by
      have h' : (U' i).1 <+: K ++ ps ++ ns := h.trans (by rw [List.append_assoc]; exact List.prefix_append _ _)
      simp only [V, h', ite_true, cut, h]
    have hL : Pats n' V K L ps := by
      have : ∀ {L : List Ty} {ks : List Kind}, Pats n' U' K L ks → Pats n' V K L ks := fun h => h.imp fun t κ h => ⟨h.1.change fun i hi => hsmall i (unk_info h.1 hi).1, h.2, h.3⟩
      exact this hd.2.1
    have hσ : ∀ j, ∀ i ∈ (σ j).unks, (U' i).1 <+: K ∧ i < n' := fun j i hi => by
      simp only [σ, fill] at hi
      split at hi
      · simp [Ty.unks] at hi
      · split at hi
        · exact hd.2.1.scope _ i hi
        · simp [Ty.unks] at hi
    have hR : Rescope U' V (K ++ ps ++ ns) (K ++ ns) σ := ⟨fun i κ hi => by
        simp only [σ, fill]
        split
        · next h => rw [List.append_assoc, List.getElem?_append_left h] at hi; exact con_PWF (by rw [List.getElem?_append_left h]; exact hi)
        · next h =>
          split
          · next h' =>
            rw [List.getElem?_append_left (by simpa using h'), List.getElem?_append_right (by omega)] at hi
            exact (hL.get hi).1.of_prefix (List.prefix_append _ _)
          · next h' =>
            rw [List.getElem?_append_right (by simp; omega)] at hi
            refine con_PWF ?_
            rw [List.getElem?_append_right (by omega), ← hi]; congr 1; simp; omega,
      fun i hi => by
        simp only [σ, fill]
        split
        · exact fun _ => Ty.noConfusion
        · next h =>
          split
          · next h' =>
            rw [List.getElem?_append_left (by simpa using h'), List.getElem?_append_right (by omega)] at hi
            exact (hL.get hi).3 rfl
          · exact fun _ => Ty.noConfusion,
      fun i hi => by
        simp only [V, hi, ite_true]
        refine ⟨?_, trivial⟩
        rcases cut_cases hi with ⟨h, e⟩ | ⟨_, _, _, e⟩ | ⟨ns₀, h, _, e⟩ <;> rw [e]
        · exact h.trans (List.prefix_append _ _)
        · exact List.prefix_append _ _
        · exact (List.prefix_append_right_inj K).mpr h⟩
    have hlow : (Den.bind (encL L) b).Low n' := by rw [← hd.1]; exact a.low
    have hSs : ∀ i, i < n → ∀ j ∈ (S i).unks, (U' j).1 <+: K := fun i hi j hj => (unk_info (a.sub i hi).1 hj).1.trans (hU i hi)
    -- the values of the constants, for solutions that agree on unknowns with a scope inside `K`
    have hc : ∀ θ θ' : Nat → Ty, (∀ j, (U' j).1 <+: K → θ j = θ' j) → ∀ i, (σ i).fillIn θ' = fill K.length ps.length (ownL (L.map (fillIn θ))) i := fun θ θ' he i => by
      rw [show (σ i).fillIn θ' = (σ i).fillIn θ from Ty.fill_congr fun j hj => (he j (hσ i j hj).1).symm]
      simp only [σ, fill, ownL_map]
      split
      · rfl
      · split <;> rfl
    .ok n' V S (b.subst σ) ⟨a.le, fun i hi => ⟨(a.sub i hi).1.change fun j hj => hsmall j (hSs i hi j hj), (a.sub i hi).2⟩, hR.pw hd.2.2,
      substD_low (fun j i hi => (hσ j i hi).2) hlow.2,
      fun θ θ' hθ hθ' he => by
        let θ₁ : Nat → Ty := fun j => if (U' j).1 <+: K then θ' j else if (U' j).1 <+: K ++ ps ++ ns then (θ' j).subst (room K.length ps.length) else (U' j).2.some
        have hs : ∀ j, (U' j).1 <+: K → θ₁ j = θ' j := fun j h => by simp [θ₁, h]
        have h₁ : Sol U' θ₁ := fun j => by
          by_cases h : (U' j).1 <+: K
          · rw [hs j h]; have := hθ' j; rwa [hsmall j h] at this
          · by_cases h' : (U' j).1 <+: K ++ ps ++ ns
            · have hj := hθ' j
              simp only [V, h', ite_true] at hj
              simp only [θ₁, h, h', ite_false, ite_true]
              rcases cut_cases h' with ⟨h₀, _⟩ | ⟨ps₀, hp, e, e'⟩ | ⟨ns₀, _, e, e'⟩
              · exact absurd h₀ h
              · rw [e'] at hj; rw [e]
                have : (θ' j).subst (room K.length ps.length) = θ' j := Ty.subst_id (fun i hi => by simp [room, hi]) hj
                rw [this]; exact hj.weaken _
              · rw [e'] at hj; rw [e]; exact Ty.subst_WF room_repl hj
            · simp only [θ₁, h, h', ite_false]; exact some_WF _ _
        have hP := a.sound θ θ₁ hθ h₁ fun i hi => by rw [he i hi]; exact Ty.fill_congr fun j hj => (hs j (hSs i hi j hj)).symm
        rw [hd.1, Den.fillIn, encL_fill] at hP
        have hown₁ : ∀ i κ, ps[i]? = some κ → (ownL (L.map (fillIn θ₁)) i).WF K κ := fun i κ hi => (hd.2.1.wf h₁).get hi
        refine ⟨_, _, hP, hR.fillD h₁ hθ' (fun i κ _ => hc θ₁ θ' hs i) (fun j hj => ?_) hd.2.2⟩
        have hj' := hθ' j
        simp only [V, hj, ite_true] at hj'
        rcases cut_cases hj with ⟨h₀, _⟩ | ⟨ps₀, hp, e, e'⟩ | ⟨ns₀, _, e, e'⟩
        · rw [hs j h₀]; have := hθ' j; rw [hsmall j h₀] at this; exact fill_old (WF_prefix h₀ this)
        · by_cases h : (U' j).1 <+: K
          · rw [hs j h]; have := hθ' j; rw [hsmall j h] at this; exact fill_old (WF_prefix h this)
          · rw [e'] at hj'; simp only [θ₁, h, hj, ite_false, ite_true]; exact fill_room hown₁ (ns₀ := []) (by simpa using hj')
        · by_cases h : (U' j).1 <+: K
          · rw [hs j h]; have := hθ' j; rw [hsmall j h] at this; exact fill_old (WF_prefix h this)
          · rw [e'] at hj'; simp only [θ₁, h, hj, ite_false, ite_true]; exact fill_room hown₁ hj',
      fun θ g hθ ⟨L₀, b₀, hP, hg⟩ => by
        obtain ⟨θ₁, h₁, h₂, h₃⟩ := a.complete θ _ hθ hP
        rw [hd.1, Den.fillIn, encL_fill] at h₃
        have eL := encL_inj (Den.bind.inj h₃).1
        have eb := (Den.bind.inj h₃).2
        have hown : ∀ i κ, ps[i]? = some κ → (ownL (L.map (fillIn θ₁)) i).WF K κ := fun i κ hi => (hd.2.1.wf h₁).get hi
        let θ' : Nat → Ty := fun j => if (U' j).1 <+: K then θ₁ j else if (U' j).1 <+: K ++ ps ++ ns then (θ₁ j).subst (fill K.length ps.length (ownL (L.map (fillIn θ₁)))) else .int
        have hs : ∀ j, (U' j).1 <+: K → θ₁ j = θ' j := fun j h => by simp [θ', h]
        have hsol : Sol V θ' := fun j => by
          by_cases h : (U' j).1 <+: K
          · rw [← hs j h, hsmall j h]; exact h₁ j
          · by_cases h' : (U' j).1 <+: K ++ ps ++ ns
            · have hj := h₁ j
              simp only [θ', V, h, h', ite_false, ite_true]
              rcases cut_cases h' with ⟨h₀, _⟩ | ⟨ps₀, hp, e, e'⟩ | ⟨ns₀, _, e, e'⟩
              · exact absurd h₀ h
              · rw [e']; rw [e] at hj
                have := Ty.subst_WF (fill_repl (ns₀ := []) hown) (t := θ₁ j) (k := (U' j).2) (by simpa using WF_prefix ((List.prefix_append_right_inj K).mpr hp) hj)
                simpa using this
              · rw [e']; rw [e] at hj; exact Ty.subst_WF (fill_repl hown) hj
            · simp only [θ', V, h, h', ite_false]; trivial
        refine ⟨θ', hsol, fun i hi => by rw [h₂ i hi]; exact Ty.fill_congr fun j hj => hs j (hSs i hi j hj), ?_⟩
        · rw [hg, eL, eb]
          refine (hR.fillD h₁ hsol (fun i κ _ => hc θ₁ θ' hs i) (fun j hj => ?_) hd.2.2).symm
          by_cases h : (U' j).1 <+: K
          · rw [← hs j h]; exact fill_old (WF_prefix h (h₁ j))
          · simp only [θ', h, hj, ite_false, ite_true]⟩

end

end OneML.Principal
