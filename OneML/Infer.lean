import OneML.InferCall

/-!
# Type inference for modules as records

The algorithm for the rules of `OneML/Functors.lean`, with functors as values. `infer f e` tries to find the types of `e` in `f` rounds; it may give up. Whenever it answers, the
answer is right and complete: it is either the best type, of which all types are instances, or `e` has no type.
-/

namespace OneML.Principal

open Ty

abbrev HasShape (K : List Kind) : ShapeR := fun ns => DenShape (K ++ ns)

/-- An algorithm for typing and matching. It may give up. -/
structure Algo where
  has : (e : ExpF) → (K : List Kind) → {n : Nat} → {U : Unks} → (Γ : Den) → Γ.PW U K → Γ.Low n → AskR n U (HasShape K) fun θ ns d => Typing.has e K (Γ.fillIn θ) ns d
  mat : (s : SigF) → s.WF → (K : List Kind) → {n : Nat} → {U : Unks} → (Γ a : Den) → Γ.PW U K → Γ.Low n → a.PW U K → a.Low n →
    Ask n U (ListShape K s.kinds) fun θ g => ∃ L, WFs K L s.kinds ∧ Typing.mat s K (Γ.fillIn θ) (a.fillIn θ) (ownL L) ∧ g = encL L

def Algo.none : Algo := ⟨fun _ _ _ _ _ _ _ => Option.none, fun _ _ _ _ _ _ _ _ _ _ _ => Option.none⟩

/-! ## Abstract types can be cut to a list -/

theorem fill_agree {k m : Nat} {own own' : Nat → Ty} (h : ∀ i, i < m → own i = own' i) : fill k m own = fill k m own' := funext fun i => by
  unfold fill; split
  · rfl
  · split
    · exact h _ (by omega)
    · rfl

theorem mat_list {s : SigF} {K : List Kind} {Γ a : Den} (ha : a.WF K) {own : Nat → Ty} (h : Typing.mat s K Γ a own) : ∃ L, WFs K L s.kinds ∧ ownL L = own := by
  have hfit := mat_fit h ha
  obtain ⟨r, big, _, _, _, _, _, hn⟩ := mat_iff.mp h
  have hget : ownL ((List.range s.kinds.length).map own) = own := funext fun i => by
    unfold ownL
    by_cases hi : i < s.kinds.length
    · simp [List.getD_eq_getElem?_getD, hi]
    · simp [List.getD_eq_getElem?_getD, hi, hn i (Nat.le_of_not_lt hi)]
  refine ⟨_, .of_get (by simp) fun i κ hκ => ?_, hget⟩
  show (ownL _ i).WF K κ
  rw [hget]; exact hfit i κ hκ

/-! ## Calls -/

section
variable {n : Nat} {U : Unks} {K : List Kind}

theorem inside_PW {d : Den} (h : d.PW U K) : d.PW (inside U K) K := h.change fun i hi => by simp [inside, Den.unk_info h hi]

theorem others_fill (θ : Nat → Ty) (s : SigF) : ∀ b : Den, s.others (b.fillIn θ) = (s.others b).fillIn θ
  | .field l d b => by by_cases e : s.names l <;> simp [Den.fillIn, SigF.others, e, others_fill θ s b]
  | .sm _ | .tc _ _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .tail _ | .bind _ _ => rfl

theorem others_PW {s : SigF} : ∀ {b : Den}, b.PW U K → (s.others b).PW U K
  | .field l' d b, h => by
    by_cases e : s.names l'
    · simp only [SigF.others, e, ite_true]; exact others_PW h.2.2
    · simp only [SigF.others, e]; exact ⟨fun h' => h.1 (SigF.others_labels h').1, h.2.1, others_PW h.2.2⟩
  | .sm _, _ | .tc _ _, _ | .mod _ _, _ | .fct _ _ _, _ | .poly _ _ _, _ | .nil, _ | .tail _, _ | .bind _ _, _ => trivial

theorem others_low {s : SigF} : ∀ {b : Den}, b.Low n → (s.others b).Low n
  | .field l' d b, h => by
    by_cases e : s.names l'
    · simp only [SigF.others, e, ite_true]; exact others_low h.2
    · simp only [SigF.others, e]; exact ⟨h.1, others_low h.2⟩
  | .sm _, _ | .tc _ _, _ | .mod _ _, _ | .fct _ _ _, _ | .poly _ _ _, _ | .nil, _ | .tail _, _ | .bind _ _, _ => trivial

instance (s : SigF) (b : Den) : Decidable (s.Ok b) :=
  decidable_of_iff (s.isLarge = false ∨ ∀ l ∈ (s.others b).labels, ∀ ls ∈ s.sig.rest.toList, l ∉ ls) (by
    unfold SigF.Ok
    cases s.isLarge <;> simp [Option.mem_toList])

theorem ok_fillIn (θ : Nat → Ty) {s : SigF} {a : Den} : s.Ok (a.fillIn θ).bigOf ↔ s.Ok a.bigOf := by
  unfold SigF.Ok; rw [bigOf_fill, others_fill, Den.fillIn_labels]

theorem at_fillIn (θ : Nat → Ty) (s : SigF) (a : Den) : s.at (a.fillIn θ).bigOf = s.at a.bigOf := by
  unfold SigF.at; rw [bigOf_fill, others_fill, Den.fillIn_labels]

theorem scoped_wide {s : SigF} (h : s.Scoped) (ls : List String) : (s.wide ls).Scoped := by
  have := kinds_same s [] ls
  rw [wide_nil] at this
  unfold SigF.Scoped; rw [(SigF.wide_labels ls s).2.2.2.1, ← this]; exact h

/-- Which large fields the rest has does not depend on the unknowns. -/
theorem call_fillIn {s : SigF} {e : ExpF} {Γ a d : Den} {ns : List Kind} (θ : Nat → Ty) : Call Typing ((Den.fct s e Γ).fillIn θ) K (a.fillIn θ) ns d ↔
    s.Ok a.bigOf ∧ ∃ own p b, Typing.mat (s.at a.bigOf) K (Γ.fillIn θ) (a.fillIn θ) own ∧ SelfF (s.at a.bigOf) K (Γ.fillIn θ) p ((s.others a.bigOf).fillIn θ) ∧
      Typing.has e (K ++ (s.at a.bigOf).kinds) (.bind p (Γ.fillIn θ)) ns b ∧ d = b.subst (fill K.length (s.at a.bigOf).kinds.length own) := by
  constructor
  · rintro ⟨_, _, _, h, h₁, h₂⟩
    cases h
    rw [at_fillIn, bigOf_fill, others_fill] at h₂
    exact ⟨(ok_fillIn θ).mp h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨s, e, _, rfl, (ok_fillIn θ).mpr h₁, ?_⟩
    rw [at_fillIn, bigOf_fill, others_fill]; exact h₂

def callA (A : Algo) (F a : Den) (hF : F.PW U K) (hFl : F.Low n) (ha : a.PW U K) (hal : a.Low n) :
    AskR n U (HasShape K) fun θ ns d => Call Typing (F.fillIn θ) K (a.fillIn θ) ns d :=
  match F, hF, hFl with
  | .fct s₀ e Γ, hF, hFl =>
    if hsc₀ : s₀.Scoped then
      if hok : s₀.Ok a.bigOf then
      let s := s₀.at a.bigOf
      have hs : s.WF := SigF.wide_WF hF.1
      have hsc : s.Scoped := scoped_wide hsc₀ _
      let β := s₀.others a.bigOf
      have hβ₀ : β.PW U K := others_PW (bigOf_PW ha)
      have hβl : β.Low n := others_low (bigOf_low hal)
      have hβ := inside_PW hβ₀
      have hΓ := inside_PW hF.2
      have hFl' : Γ.Low n := hFl
      have ha' := inside_PW ha
      let U₀ := inside U K
      -- what the abstract types stand for, and the body
      let r : AskR n U₀ (BodyShape K s.kinds) fun θ ns g => ∃ L, WFs K L s.kinds ∧ Typing.mat s K (Γ.fillIn θ) (a.fillIn θ) (ownL L) ∧ ∃ p, SelfF s K (Γ.fillIn θ) p (β.fillIn θ) ∧
          ∃ ms b, Typing.has e (K ++ s.kinds) (.bind p (Γ.fillIn θ)) ms b ∧ ns = ms ∧ g = .bind (encL L) b :=
        .list (P₂ := fun θ L ns g => ∃ p, SelfF s K (Γ.fillIn θ) p (β.fillIn θ) ∧ ∃ ms b, Typing.has e (K ++ s.kinds) (.bind p (Γ.fillIn θ)) ms b ∧ ns = ms ∧ g = .bind (encL L) b)
          (A.mat s hs K Γ a hΓ hFl' ha' hal) (fun L θ θ₂ ns g he h => by dsimp only; rw [← Den.fill_low he hFl', ← Den.fill_low he hβl]; exact h) fun n₁ U₁ S₁ L _ hS₁ hL =>
        have hΓ₁ := Den.sub_PW hS₁ hΓ hFl'; have hl₁ := Den.sub_low hS₁ hFl'
        have hβ₁ := Den.sub_PW hS₁ hβ hβl; have hβl₁ := Den.sub_low hS₁ hβl
        Option.bind (selfA s hs hsc (Γ.fillIn S₁) hΓ₁ hl₁ (β.fillIn S₁) hβ₁ hβl₁) fun sa =>
        AskR.congr (Q := fun θ ns g => ∃ p, SelfF s K ((Γ.fillIn S₁).fillIn θ) p ((β.fillIn S₁).fillIn θ) ∧ ∃ ms b, Typing.has e (K ++ s.kinds) (.bind p ((Γ.fillIn S₁).fillIn θ)) ms b ∧ ns = ms ∧
            g = .bind (encL (L.map (fillIn θ))) b) (fun θ ns g _ => by rw [Den.fill_after hS₁ θ hΓ hFl', Den.fill_after hS₁ θ hβ hβl]) <|
        .after (P₂ := fun θ p ns g => ∃ ms b, Typing.has e (K ++ s.kinds) (.bind p ((Γ.fillIn S₁).fillIn θ)) ms b ∧ ns = ms ∧ g = .bind (encL (L.map (fillIn θ))) b)
          (fun p θ θ₂ ns g he h => by dsimp only; rw [← Den.fill_low he hl₁, ← hL.local he]; exact h) sa fun n₂ U₂ S₂ p _ hS₂ hp hpl =>
        have hΓ₂ := Den.sub_PW hS₂ hΓ₁ hl₁; have hl₂ := Den.sub_low hS₂ hl₁; have hL₂ := hL.sub hS₂
        have hB : (Den.bind p ((Γ.fillIn S₁).fillIn S₂)).PW U₂ (K ++ s.kinds) := ⟨hp, hΓ₂.of_prefix (List.prefix_append _ _)⟩
        have hBl : (Den.bind p ((Γ.fillIn S₁).fillIn S₂)).Low n₂ := ⟨hpl, hl₂⟩
        AskR.congr (Q := fun θ ns g => ∃ ms b, Typing.has e (K ++ s.kinds) ((Den.bind p ((Γ.fillIn S₁).fillIn S₂)).fillIn θ) ms b ∧ ns = ms ∧ g = .bind (encL ((L.map (fillIn S₂)).map (fillIn θ))) b)
          (fun θ ns g _ => by rw [Den.fillIn, Den.fill_after hS₂ θ hΓ₁ hl₁, hL.after hS₂]) <|
        .andThen (P₂ := fun θ ms b ns g => ns = ms ∧ g = .bind (encL ((L.map (fillIn S₂)).map (fillIn θ))) b) (A.has e (K ++ s.kinds) _ hB hBl)
          (fun ms b θ θ₂ ns g he h => by dsimp only; rw [← hL₂.local he]; exact h) fun ms n₃ U₃ S₃ b _ hS₃ hb hbl =>
        have hL₃ := hL₂.sub hS₃
        .const ms (.pure (.bind (encL ((L.map (fillIn S₂)).map (fillIn S₃))) b) ⟨_, _, rfl, hL₃, hb⟩ ⟨hL₃.low, hbl⟩ fun θ g _ => by rw [Den.fillIn, encL_fill, hL₂.after hS₃])
      -- the parameters are filled in
      r.map fun r => ⟨r.ns, focus K (fun U U' n n' d hn h hl he => h.change fun i hi => he i (Den.low_iff.mp hl i hi))
          (fun θ θ₂ g he h => by
            have e₁ : (Den.fct s₀ e Γ).fillIn θ = (Den.fct s₀ e Γ).fillIn θ₂ := Den.fill_congr fun i hi => he i ((Den.low_iff (d := .fct s₀ e Γ)).mp hFl i hi) (Den.unk_info (d := .fct s₀ e Γ) hF hi)
            have e₂ : a.fillIn θ = a.fillIn θ₂ := Den.fill_congr fun i hi => he i (Den.low_iff.mp hal i hi) (Den.unk_info ha hi)
            rw [← e₁, ← e₂]; exact h)
          ((rescope (fun i _ => inside_flat U K i) r.ans).congr fun θ g hθ => by
            constructor
            · rintro ⟨L, b, ⟨L', hL', h₁, p, h₂, ms, b', h₃, e₁, e₂⟩, rfl⟩
              subst e₁; obtain ⟨e₃, rfl⟩ := Den.bind.inj e₂; obtain rfl := encL_inj e₃
              exact (call_fillIn θ).mpr ⟨hok, _, p, b, h₁, h₂, h₃, rfl⟩
            · intro h
              obtain ⟨_, own, p, b, h₁, h₂, h₃, rfl⟩ := (call_fillIn θ).mp h
              obtain ⟨L, hL, h₄⟩ := mat_list (Den.fill_WF hθ ha') h₁
              subst h₄
              exact ⟨L, b, ⟨L, hL, h₁, p, h₂, _, b, h₃, rfl, rfl⟩, rfl⟩),
        fun θ ns d hθ h => by
          -- forget the unknowns with other scopes
          let θ₂ : Nat → Ty := fun i => if (U i).1 <+: K then θ i else .int
          have h₂ : Sol (inside U K) θ₂ := fun i => by
            unfold inside; by_cases h : (U i).1 <+: K
            · simp only [θ₂, h, ite_true]; exact hθ i
            · simp only [θ₂, h, ite_false]; trivial
          have e₁ : (Den.fct s₀ e Γ).fillIn θ = (Den.fct s₀ e Γ).fillIn θ₂ := Den.fill_congr fun i hi => by simp [θ₂, Den.unk_info (d := .fct s₀ e Γ) hF hi]
          have e₂ : a.fillIn θ = a.fillIn θ₂ := Den.fill_congr fun i hi => by simp [θ₂, Den.unk_info ha hi]
          rw [e₁, e₂] at h
          obtain ⟨_, own, p, b, h₁, h₂', h₃, rfl⟩ := (call_fillIn θ₂).mp h
          obtain ⟨L, hL, h₄⟩ := mat_list (Den.fill_WF h₂ ha') h₁
          subst h₄
          exact r.uniq θ₂ ns _ h₂ ⟨L, hL, h₁, p, h₂', _, b, h₃, rfl, rfl⟩⟩
      else .no fun θ ns d _ h => hok ((call_fillIn θ).mp h).1
    else none
  | .sm _, _, _ | .tc _ _, _, _ | .mod _ _, _, _ | .poly _ _ _, _, _ | .nil, _, _ | .tail _, _, _ | .bind _ _, _, _ | .field _ _ _, _, _ => .no fun θ ns d _ ⟨_, _, _, e, _⟩ => by cases e

end

/-! ## Matching -/

section
variable {K : List Kind}

theorem bigOf_labels (θ : Nat → Ty) (m : Den) : (m.fillIn θ).bigOf.labels = m.bigOf.labels := by rw [bigOf_fill, Den.fillIn_labels]

/-! ## Using a value again -/

/-- The type of an expression that must be small and makes nothing abstract -/
def hasT (A : Algo) (e : ExpF) (K : List Kind) {n : Nat} {U : Unks} (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) : AskT n U K .ty fun θ t => Typing.has e K (Γ.fillIn θ) [] (.sm t) :=
  Ask.congr (P := fun θ g => ∃ ms d, Typing.has e K (Γ.fillIn θ) ms d ∧ (ms = [] ∧ ∃ t, d = .sm t ∧ t.WF K .ty ∧ g = .sm t))
    (fun θ g _ => ⟨fun ⟨_, _, h, h', t, h'', hw, e⟩ => ⟨t, e, hw, by subst h'; subst h''; exact h⟩, fun ⟨t, e, hw, h⟩ => ⟨_, _, h, rfl, t, rfl, hw, e⟩⟩) <|
  AskR.thenA (P₂ := fun _ ms d g => ms = [] ∧ ∃ t, d = .sm t ∧ t.WF K .ty ∧ g = .sm t) (A.has e K Γ hΓ hΓl) (fun _ _ _ _ _ _ h => h) fun ms n₁ U₁ S₁ d _ _ hd hdl =>
  if hm : ms = [] then
    match d, hd, hdl with
    | .sm t, hd, hdl =>
      have hd : PWF U₁ K t .ty := by have : (Den.sm t).PW U₁ (K ++ ms) := hd; rw [hm, List.append_nil] at this; exact this
      .pure (.sm t) ⟨t, rfl, hd⟩ hdl fun θ g hθ => ⟨fun ⟨_, _, h, _, e⟩ => by rw [e, ← h], fun e => ⟨hm, _, rfl, fillIn_WF hθ hd, e⟩⟩
    | .tc _ _, _, _ | .mod _ _, _, _ | .fct _ _ _, _, _ | .poly _ _ _, _, _ | .nil, _, _ | .tail _, _, _ | .bind _ _, _, _ | .field _ _ _, _, _ => .no fun _ _ _ ⟨_, _, h, _⟩ => by cases h
  else .no fun _ _ _ h => hm h.1

/-- What a name or a field gives when it is used -/
def Used (K : List Kind) (E d : Den) : Prop := (∃ e Γ₀ a, E = .poly e Γ₀ a ∧ Typing.has e K Γ₀ [] d) ∨ ((∀ e Γ₀ a, E ≠ .poly e Γ₀ a) ∧ d = E)

def useA (A : Algo) {n : Nat} {U : Unks} (E : Den) (hE : E.PW U K) (hEl : E.Low n) : Ask n U (DenShape K) fun θ d => Used K (E.fillIn θ) d :=
  match hp : E with
  | .poly e Γ₀ a =>
    Ask.congr (P := fun θ d => ∃ ms d', Typing.has e K (Γ₀.fillIn θ) ms d' ∧ ms = [] ∧ d = d')
      (fun θ d _ => by
        constructor
        · rintro ⟨ms, d', h, rfl, rfl⟩; exact .inl ⟨e, _, _, rfl, h⟩
        · rintro (⟨_, _, _, e', h'⟩ | ⟨h', _⟩)
          · cases e'; exact ⟨_, _, h', rfl, rfl⟩
          · exact absurd rfl (h' _ _ _)) <|
    AskR.thenA (P₂ := fun _ ms d' d => ms = [] ∧ d = d') (A.has e K Γ₀ hE.1 hEl.1) (fun _ _ _ _ _ _ h => h) fun ms n₁ U₁ S₁ d _ _ hd hdl =>
      if hm : ms = [] then .pure d (by subst hm; have : d.PW U₁ (K ++ []) := hd; rwa [List.append_nil] at this) hdl fun θ g _ => ⟨(·.2), fun h => ⟨hm, h⟩⟩ else .no fun _ _ _ h => hm h.1
  | .sm _ | .tc _ _ | .mod _ _ | .fct _ _ _ | .nil | .tail _ | .bind _ _ | .field _ _ _ =>
    .pure E (by subst hp; exact hE) (by subst hp; exact hEl) fun θ g _ => by
      subst hp
      exact ⟨fun h => h.elim (fun ⟨_, _, _, e', _⟩ => by cases e') (·.2), fun h => .inr ⟨fun _ _ _ h => (by cases h), h⟩⟩

/-- An instance of each polymorphic field that `p` chooses, put into the row `r` -/
def lowA (A : Algo) (p : Option String → Bool) : (b : Den) → {n : Nat} → {U : Unks} → (r : Ty) → (ls : List String) → b.PW U K → b.Low n → PWF U K r (.row (b.labels ++ ls)) → (∀ i ∈ r.unks, i < n) →
    (∀ l ∈ b.labels, l ∉ ls) → AskT n U K (.row ls) fun θ r' => LowAt Typing K p (r.fillIn θ) (b.fillIn θ) r'
  | .nil, _, _, r, _, _, _, hr, hrl, _ | .tail true, _, _, r, _, _, _, hr, hrl, _ => .known r hr hrl fun _ _ _ _ => Iff.rfl
  | .tail false, _, _, r, _, _, _, hr, hrl, _ =>
    if hp : p none = false then .known r hr hrl fun _ _ _ _ => ⟨(·.2), fun h => ⟨hp, h⟩⟩ else .no fun _ _ _ _ h => hp h.1
  | .field l d b, n, U, r, ls, hb, hbl, hr, hrl, hd =>
    if hp : p (some l) then
      have hl : l ∉ ls := hd l List.mem_cons_self
      Ask.congr (P := fun θ g => ∃ r₁ : Ty, r₁.WF K (.row (l :: ls)) ∧ LowAt Typing K p (r.fillIn θ) (b.fillIn θ) r₁ ∧ ∃ t : Ty, t.WF K .ty ∧ Typing.has (.low (.var 0)) K (.bind (d.fillIn θ) .nil) [] (.sm t) ∧ g = .sm (r₁.insert l t))
        (fun θ g _ => by
          simp only [Den.fillIn, LowAt, hp, ite_true]
          exact ⟨fun ⟨r₁, h₁, h₂, t, h₃, h₄, e⟩ => ⟨_, e, WF_insert hl h₃ h₁, t, r₁, h₄, h₂, rfl⟩,
            fun ⟨_, e, hw, t, r₁, h₁, h₂, e'⟩ => by subst e'; have := WF_of_insert hw; exact ⟨r₁, this.2.2, h₂, t, this.2.1, h₁, e⟩⟩) <|
      AskT.next (P₂ := fun θ r₁ g => ∃ t : Ty, t.WF K .ty ∧ Typing.has (.low (.var 0)) K (.bind (d.fillIn θ) .nil) [] (.sm t) ∧ g = .sm (r₁.insert l t))
        (lowA A p b r (l :: ls) hb.2.2 hbl.2 (hr.mono_row fun l' h => by simp only [Den.labels, List.mem_append, List.mem_cons] at h ⊢; rcases h with h | h | h <;> simp [h]) hrl
          (fun l' h' h => (List.mem_cons.mp h).elim (fun e => hb.1 (e ▸ h')) (hd l' (List.mem_cons_of_mem _ h'))))
        (fun r₁ θ θ₂ g he h => by dsimp only; rw [← Den.fill_low he hbl.1]; exact h) fun n₁ U₁ S₁ r₁ _ hS₁ hr₁ hrl₁ =>
      have hd₁ : (Den.bind (d.fillIn S₁) .nil).PW U₁ K := ⟨Den.sub_PW hS₁ hb.2.1 hbl.1, trivial⟩
      Ask.congr (P := fun θ g => ∃ t : Ty, t.WF K .ty ∧ Typing.has (.low (.var 0)) K ((Den.bind (d.fillIn S₁) .nil).fillIn θ) [] (.sm t) ∧ g = .sm ((r₁.fillIn θ).insert l t))
        (fun θ g _ => by rw [Den.fillIn, Den.fill_after hS₁ θ hb.2.1 hbl.1]; rfl) <|
      AskT.next (P₂ := fun θ t g => g = .sm ((r₁.fillIn θ).insert l t)) (hasT A (.low (.var 0)) K _ hd₁ ⟨Den.sub_low hS₁ hbl.1, trivial⟩)
        (fun t θ θ₂ g he h => by rw [h, fill_low hrl₁ he]) fun n₂ U₂ S₂ t _ hS₂ ht htl =>
      .pure (.sm (.cons l t (r₁.fillIn S₂))) ⟨_, rfl, hl, ht, sub_PWF hS₂ hr₁ hrl₁⟩ (fun i hi => (List.mem_append.mp hi).elim (htl i) (sub_low hS₂ hrl₁ i))
        fun θ g _ => by rw [← Ans.fill_after (n' := n₂) (fun i hi => (hS₂ i hi).1) θ hr₁ hrl₁]; rfl
    else
      (lowA A p b r ls hb.2.2 hbl.2 (hr.mono_row fun l' h => List.mem_cons_of_mem _ h) hrl fun l' h' => hd l' (List.mem_cons_of_mem _ h')).congr fun θ g _ => by
        simp only [Den.fillIn, LowAt, hp]; exact Iff.rfl
  | .sm _, _, _, _, _, _, _, _, _, _ | .tc _ _, _, _, _, _, _, _, _, _, _ | .mod _ _, _, _, _, _, _, _, _, _, _ | .fct _ _ _, _, _, _, _, _, _, _, _, _ | .poly _ _ _, _, _, _, _, _, _, _, _, _
  | .bind _ _, _, _, _, _, _, _, _, _, _ => .no fun _ _ _ _ h => h

/-- `j` new unknowns -/
def freshL (K : List Kind) : (j : Nat) → {n : Nat} → {U : Unks} → Ask n U (ListShape K (List.replicate j .ty)) fun _ g => ∃ L, WFs K L (List.replicate j .ty) ∧ True ∧ g = encL L
  | 0, _, _ => .pure .nil ⟨[], rfl, trivial⟩ trivial fun θ g _ => ⟨fun ⟨L, hL, _, e⟩ => by cases L with
      | nil => exact e
      | cons _ _ => exact hL.elim, fun e => ⟨[], trivial, trivial, e⟩⟩
  | j + 1, n, U =>
    Ask.congr (P := fun θ g => ∃ t : Ty, t.WF K .ty ∧ ∃ L, WFs K L (List.replicate j .ty) ∧ True ∧ g = encL (t :: L))
      (fun θ g _ => ⟨fun ⟨t, ht, L, hL, _, e⟩ => ⟨t :: L, ⟨ht, hL⟩, trivial, e⟩, fun ⟨L, hL, _, e⟩ => by cases L with
        | nil => exact hL.elim
        | cons t L => exact ⟨t, hL.1, L, hL.2, trivial, e⟩⟩) <|
    .fresh (P₂ := fun _ t g => ∃ L, WFs K L (List.replicate j .ty) ∧ True ∧ g = encL (t :: L)) K .ty (fun _ _ _ _ _ h => h) fun n₁ U₁ S₁ t _ _ ht htl =>
    .list (P₂ := fun θ L g => g = encL (t.fillIn θ :: L)) (freshL K j) (fun L θ θ₂ g he h => by dsimp only; rw [← fill_low htl he]; exact h) fun n₂ U₂ S₂ L _ hS₂ hL =>
    have hL' : Pats n₂ U₂ K (t.fillIn S₂ :: L) (List.replicate (j + 1) .ty) := ⟨⟨sub_PWF hS₂ ht htl, sub_low hS₂ htl, fun h => absurd trivial h⟩, hL⟩
    .pure (encL (t.fillIn S₂ :: L)) ⟨_, rfl, hL'⟩ hL'.low fun θ g _ => by rw [encL_fill, List.map_cons, Ans.fill_after (n' := n₂) (fun i hi => (hS₂ i hi).1) θ ht htl]

/-- Functor fields and polymorphic values, without the type constructors -/
def FunFits (K : List Kind) (Γ m big : Den) : SigF → Prop
  | .base _ | .large _ _ _ => True
  | .func l a b s => (∃ F p ms d own, big.look l = some F ∧ a.WF ∧ b.WF ∧ SelfF a K Γ p ∧ Call Typing F (K ++ a.kinds) p ms d ∧ b.Ok d.bigOf ∧
      Typing.mat b (K ++ a.kinds ++ ms) (.bind p Γ) d own) ∧ FunFits K Γ m big s
  | .con _ _ s => FunFits K Γ m big s
  | .val l j w s => (∃ t, Typing.has (.low (.dot (.var 0) l)) (K ++ List.replicate j .ty) (.bind m .nil) [] (.sm t) ∧
      w.Is (K ++ List.replicate j .ty) (envOf Γ) (news K.length j) t) ∧ FunFits K Γ m big s

/-- The type constructors -/
def ConFits (big : Den) (own : Nat → Ty) : SigF → Nat → Prop
  | .base _, _ | .large _ _ _, _ => True
  | .func _ _ _ s, m | .val _ _ _ s, m => ConFits big own s m
  | .con l j s, m => (∃ b, big.look l = some (.tc j b) ∧ own m = .lam j b) ∧ ConFits big own s (m + 1)

theorem matFuns_iff {Γ m₀ big : Den} {own : Nat → Ty} : ∀ {s : SigF} {m : Nat}, MatFuns Typing K Γ m₀ big own s m ↔ ConFits big own s m ∧ FunFits K Γ m₀ big s
  | .base _, _ | .large _ _ _, _ => ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
  | .func _ _ _ s, m | .val _ _ _ s, m => by simp only [MatFuns, ConFits, FunFits, matFuns_iff (s := s) (m := m)]; exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨b, a, c⟩ => ⟨a, b, c⟩⟩
  | .con _ _ s, m => by simp only [MatFuns, ConFits, FunFits, matFuns_iff (s := s) (m := m + 1), and_assoc]

/-- What a module gives for the constructors of a signature -/
def consL (big : Den) : SigF → Option (List Ty)
  | .base _ | .large _ _ _ => some []
  | .func _ _ _ s | .val _ _ _ s => consL big s
  | .con l m s => match big.look l with
    | some (.tc m' b) => if m = m' then (consL big s).map (.lam m b :: ·) else none
    | _ => none

theorem consL_pats {n : Nat} {U : Unks} {big : Den} (hb : big.PW U K) (hl : big.Low n) : ∀ {s : SigF} {C : List Ty}, consL big s = some C → Pats n U K C s.conKinds
  | .base _, _, h | .large _ _ _, _, h => by cases h; trivial
  | .func _ _ _ s, _, h | .val _ _ _ s, _, h => consL_pats hb hl (s := s) h
  | .con l m s, C, h => by
    unfold consL at h; split at h
    · next m' b hk =>
      split at h
      · next e =>
        subst e
        obtain ⟨C', h₁, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨⟨⟨rfl, look_PWD hb hk⟩, look_lowD hl hk, fun _ _ => Ty.noConfusion⟩, consL_pats hb hl (s := s) h₁⟩
      · cases h
    · cases h

theorem consL_some {big : Den} (θ : Nat → Ty) {own : Nat → Ty} : ∀ {s : SigF} {C : List Ty} {m : Nat}, consL big s = some C →
    (ConFits (big.fillIn θ) own s m ↔ ∀ j, j < C.length → own (m + j) = ownL (C.map (fillIn θ)) j)
  | .base _, _, _, h | .large _ _ _, _, _, h => by cases h; exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => trivial⟩
  | .func _ _ _ s, _, m, h | .val _ _ _ s, _, m, h => consL_some θ (s := s) (m := m) h
  | .con l m₀ s, C, m, h => by
    unfold consL at h; split at h
    · next m' b hk =>
      split at h
      · next e =>
        subst e
        obtain ⟨C', h₁, rfl⟩ := Option.map_eq_some_iff.mp h
        have hl : (big.fillIn θ).look l = some (.tc m₀ (b.fillIn θ)) := by rw [look_fillD, hk]; rfl
        simp only [ConFits, hl, consL_some θ (own := own) (s := s) (m := m + 1) h₁]
        constructor
        · rintro ⟨⟨b', e, h₂⟩, h₃⟩ j hj
          cases e
          cases j with
          | zero => exact h₂
          | succ j => rw [show m + (j + 1) = m + 1 + j by omega]; exact h₃ j (by simpa using hj)
        · intro h₂
          exact ⟨⟨_, rfl, h₂ 0 (by simp)⟩, fun j hj => by rw [show m + 1 + j = m + (j + 1) by omega]; exact h₂ (j + 1) (by simpa using hj)⟩
      · cases h
    · cases h

theorem consL_none {big : Den} (θ : Nat → Ty) {own : Nat → Ty} : ∀ {s : SigF} {m : Nat}, consL big s = none → ¬ ConFits (big.fillIn θ) own s m
  | .base _, _, h | .large _ _ _, _, h => by cases h
  | .func _ _ _ s, m, h | .val _ _ _ s, m, h => consL_none θ (s := s) (m := m) h
  | .con l m₀ s, m, h => fun ⟨⟨b, h₁, _⟩, h₂⟩ => by
    rw [look_fillD] at h₁
    cases hk : big.look l with
    | none => rw [hk] at h₁; cases h₁
    | some d => rw [hk] at h₁; cases d with
      | tc m' b' =>
        obtain rfl : m' = m₀ := (Den.tc.inj (Option.some.inj h₁)).1
        unfold consL at h; rw [hk] at h; simp only [ite_true] at h
        exact consL_none θ (s := s) (Option.map_eq_none_iff.mp h) h₂
      | _ => cases h₁

/-- Functor fields and polymorphic values -/
def funsA (A : Algo) : (s : SigF) → {n : Nat} → {U : Unks} → (Γ m big : Den) → Γ.PW U K → Γ.Low n → m.PW U K → m.Low n → big.PW U K → big.Low n →
    AskC n U fun θ => FunFits K (Γ.fillIn θ) (m.fillIn θ) (big.fillIn θ) s
  | .base _, _, _, _, _, _, _, _, _, _, _, _ | .large _ _ _, _, _, _, _, _, _, _, _, _, _, _ => .true fun _ _ => trivial
  | .con _ _ s, _, _, Γ, m, big, hΓ, hΓl, hm, hml, hb, hbl => funsA A s Γ m big hΓ hΓl hm hml hb hbl
  | .val l j w s, n, U, Γ, m, big, hΓ, hΓl, hm, hml, hb, hbl =>
    let K' := K ++ List.replicate j .ty
    have hpre : K <+: K' := List.prefix_append _ _
    have ho : ∀ {n' : Nat} {U' : Unks}, OwnOK n' U' K' (List.replicate j .ty) (news K.length j) := fun {n' U'} => by have := news_ok (n := n') (U := U') (K := K) (List.replicate j .ty); rwa [List.length_replicate] at this
    let one : AskC n U fun θ => ∃ t, Typing.has (.low (.dot (.var 0) l)) K' (.bind (m.fillIn θ) .nil) [] (.sm t) ∧ w.Is K' (envOf (Γ.fillIn θ)) (news K.length j) t :=
      Ask.congr (P := fun θ g => ∃ t : Ty, t.WF K' .ty ∧ Typing.has (.low (.dot (.var 0) l)) K' ((Den.bind m .nil).fillIn θ) [] (.sm t) ∧ (g = .nil ∧ w.Is K' (envOf (Γ.fillIn θ)) (news K.length j) t))
        (fun θ g hθ => ⟨fun ⟨t, _, h₁, e, h₂⟩ => ⟨e, t, h₁, h₂⟩, fun ⟨e, t, h₁, h₂⟩ => ⟨t, by
          have := typing_WF h₁ (show (Den.bind (m.fillIn θ) .nil).WF K' from ⟨(Den.fill_WF hθ hm).weaken _, trivial⟩); rw [List.append_nil] at this; exact this, h₁, e, h₂⟩⟩) <|
      AskT.next (P₂ := fun θ t g => g = .nil ∧ w.Is K' (envOf (Γ.fillIn θ)) (news K.length j) t) (hasT A (.low (.dot (.var 0) l)) K' (.bind m .nil) ⟨hm.of_prefix hpre, trivial⟩ ⟨hml, trivial⟩)
        (fun t θ θ₂ g he h => by dsimp only; rw [← Den.fill_low he hΓl]; exact h) fun n₁ U₁ S₁ t _ hS₁ ht htl =>
      (isA w (Γ.fillIn S₁) (news K.length j) t ((Den.sub_PW hS₁ hΓ hΓl).of_prefix hpre) (Den.sub_low hS₁ hΓl) ho ht htl).congr fun θ g _ => by
        dsimp only; unfold Means; rw [news_fill, Den.fill_after hS₁ θ hΓ hΓl]
    Ask.congr (P := fun θ g => (∃ t, Typing.has (.low (.dot (.var 0) l)) K' (.bind (m.fillIn θ) .nil) [] (.sm t) ∧ w.Is K' (envOf (Γ.fillIn θ)) (news K.length j) t) ∧
        g = .nil ∧ FunFits K (Γ.fillIn θ) (m.fillIn θ) (big.fillIn θ) s) (fun θ g _ => ⟨fun ⟨h₁, e, h₂⟩ => ⟨e, h₁, h₂⟩, fun ⟨e, h₁, h₂⟩ => ⟨h₁, e, h₂⟩⟩) <|
    .check one (fun θ θ₂ g he h => by rw [← Den.fill_low he hΓl, ← Den.fill_low he hbl, ← Den.fill_low he hml]; exact h) fun n₁ U₁ S₁ _ hS₁ =>
    (funsA A s _ _ _ (Den.sub_PW hS₁ hΓ hΓl) (Den.sub_low hS₁ hΓl) (Den.sub_PW hS₁ hm hml) (Den.sub_low hS₁ hml) (Den.sub_PW hS₁ hb hbl) (Den.sub_low hS₁ hbl)).congr fun θ g _ => by
      dsimp only
      rw [Den.fill_after hS₁ θ hΓ hΓl, Den.fill_after hS₁ θ hb hbl, Den.fill_after hS₁ θ hm hml]
  | .func l a b s, n, U, Γ, m, big, hΓ, hΓl, hm, hml, hb, hbl =>
    match hF : big.look l with
    | none => .false fun θ _ ⟨⟨F, _, _, _, _, h, _⟩, _⟩ => by rw [look_fillD, hF] at h; cases h
    | some F =>
    if hab : a.WF ∧ b.WF then
      if hsc : a.Scoped ∧ b.Scoped then
        have hFp := look_PWD hb hF; have hFl := look_lowD hbl hF
        let one : AskC n U fun θ => ∃ p ms d own, SelfF a K (Γ.fillIn θ) p ∧ Call Typing (F.fillIn θ) (K ++ a.kinds) p ms d ∧ b.Ok d.bigOf ∧ Typing.mat b (K ++ a.kinds ++ ms) (.bind p (Γ.fillIn θ)) d own :=
          Option.bind (selfA a hab.1 hsc.1 Γ hΓ hΓl) fun sa =>
          Ask.congr (P := fun θ g => ∃ p, SelfF a K (Γ.fillIn θ) p ∧ ∃ ms d, Call Typing (F.fillIn θ) (K ++ a.kinds) p ms d ∧ d.WF (K ++ a.kinds ++ ms) ∧
              g = .nil ∧ b.Ok d.bigOf ∧ ∃ own, Typing.mat b (K ++ a.kinds ++ ms) (.bind p (Γ.fillIn θ)) d own)
            (fun θ g hθ => ⟨fun ⟨p, h₁, ms, d, h₂, _, e, hk, own, h₃⟩ => ⟨e, p, ms, d, own, h₁, h₂, hk, h₃⟩, fun ⟨e, p, ms, d, own, h₁, h₂, hk, h₃⟩ => ⟨p, h₁, ms, d, h₂,
                call_WF h₂ ((Den.fill_WF hθ hFp).weaken _) (by obtain ⟨_, _, _, h⟩ := h₁; exact h), e, hk, own, h₃⟩⟩) <|
          .after (P₂ := fun θ p g => ∃ ms d, Call Typing (F.fillIn θ) (K ++ a.kinds) p ms d ∧ d.WF (K ++ a.kinds ++ ms) ∧ g = .nil ∧ b.Ok d.bigOf ∧ ∃ own, Typing.mat b (K ++ a.kinds ++ ms) (.bind p (Γ.fillIn θ)) d own)
            (fun p θ θ₂ g he h => by dsimp only; rw [← Den.fill_low he hΓl, ← Den.fill_low he hFl]; exact h) sa fun n₁ U₁ S₁ p _ hS₁ hp hpl =>
          have hΓ₁ := Den.sub_PW hS₁ hΓ hΓl; have hl₁ := Den.sub_low hS₁ hΓl
          have hF₁ := (Den.sub_PW hS₁ hFp hFl).of_prefix (List.prefix_append K a.kinds); have hFl₁ := Den.sub_low hS₁ hFl
          Ask.congr (P := fun θ g => ∃ ms d, Call Typing ((F.fillIn S₁).fillIn θ) (K ++ a.kinds) (p.fillIn θ) ms d ∧ d.WF (K ++ a.kinds ++ ms) ∧ g = .nil ∧ b.Ok d.bigOf ∧
              ∃ own, Typing.mat b (K ++ a.kinds ++ ms) ((Den.bind p (Γ.fillIn S₁)).fillIn θ) d own)
            (fun θ g _ => by rw [Den.fillIn, Den.fill_after hS₁ θ hΓ hΓl, Den.fill_after hS₁ θ hFp hFl]) <|
          AskR.thenA (P₂ := fun θ ms d g => d.WF (K ++ a.kinds ++ ms) ∧ g = .nil ∧ b.Ok d.bigOf ∧ ∃ own, Typing.mat b (K ++ a.kinds ++ ms) ((Den.bind p (Γ.fillIn S₁)).fillIn θ) d own)
            (callA A _ p hF₁ hFl₁ hp hpl) (fun ms d θ θ₂ g he h => by dsimp only; rw [← Den.fill_low (d := .bind p (Γ.fillIn S₁)) he ⟨hpl, hl₁⟩]; exact h) fun ms n₂ U₂ S₂ d _ hS₂ hd hdl =>
          have hB₁ : (Den.bind p (Γ.fillIn S₁)).PW U₁ (K ++ a.kinds) := ⟨hp, hΓ₁.of_prefix (List.prefix_append _ _)⟩
          have hBl₁ : (Den.bind p (Γ.fillIn S₁)).Low n₁ := ⟨hpl, hl₁⟩
          if hk : b.Ok d.bigOf then
          Ask.congr (P := fun θ g => ∃ L, WFs (K ++ a.kinds ++ ms) L b.kinds ∧ Typing.mat b (K ++ a.kinds ++ ms) (((Den.bind p (Γ.fillIn S₁)).fillIn S₂).fillIn θ) (d.fillIn θ) (ownL L) ∧ g = .nil)
            (fun θ g hθ => by
              have hdw := Den.fill_WF hθ hd
              rw [Den.fill_after hS₂ θ hB₁ hBl₁]
              exact ⟨fun ⟨L, _, h, e⟩ => ⟨hdw, e, (ok_fillIn θ).mpr hk, _, h⟩, fun ⟨_, e, _, own, h⟩ => by obtain ⟨L, hL, e'⟩ := mat_list hdw h; subst e'; exact ⟨L, hL, h, e⟩⟩) <|
          .list (P₂ := fun _ _ g => g = .nil) (A.mat b hab.2 (K ++ a.kinds ++ ms) _ d ((Den.sub_PW hS₂ hB₁ hBl₁).of_prefix (List.prefix_append _ _)) (Den.sub_low hS₂ hBl₁) hd hdl)
            (fun _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ => .pure .nil rfl trivial fun _ _ _ => Iff.rfl
          else .no fun θ g _ h => hk ((ok_fillIn θ).mp h.2.2.1)
        Ask.congr (P := fun θ g => (∃ p ms d own, SelfF a K (Γ.fillIn θ) p ∧ Call Typing (F.fillIn θ) (K ++ a.kinds) p ms d ∧ b.Ok d.bigOf ∧ Typing.mat b (K ++ a.kinds ++ ms) (.bind p (Γ.fillIn θ)) d own) ∧
            g = .nil ∧ FunFits K (Γ.fillIn θ) (m.fillIn θ) (big.fillIn θ) s)
          (fun θ g _ => by
            have hl : (big.fillIn θ).look l = some (F.fillIn θ) := by rw [look_fillD, hF]; rfl
            constructor
            · rintro ⟨⟨p, ms, d, own, h₁, h₂, hk, h₃⟩, e, h₄⟩; exact ⟨e, ⟨_, p, ms, d, own, hl, hab.1, hab.2, h₁, h₂, hk, h₃⟩, h₄⟩
            · rintro ⟨e, ⟨F', p, ms, d, own, hl', _, _, h₁, h₂, hk, h₃⟩, h₄⟩
              rw [hl] at hl'; cases hl'; exact ⟨⟨p, ms, d, own, h₁, h₂, hk, h₃⟩, e, h₄⟩) <|
        .check one (fun θ θ₂ g he h => by rw [← Den.fill_low he hΓl, ← Den.fill_low he hbl, ← Den.fill_low he hml]; exact h) fun n₁ U₁ S₁ _ hS₁ =>
        (funsA A s _ _ _ (Den.sub_PW hS₁ hΓ hΓl) (Den.sub_low hS₁ hΓl) (Den.sub_PW hS₁ hm hml) (Den.sub_low hS₁ hml) (Den.sub_PW hS₁ hb hbl) (Den.sub_low hS₁ hbl)).congr fun θ g _ => by
          dsimp only
          rw [Den.fill_after hS₁ θ hΓ hΓl, Den.fill_after hS₁ θ hb hbl, Den.fill_after hS₁ θ hm hml]
      else none
    else .false fun θ _ ⟨⟨_, _, _, _, _, _, h₁, h₂, _⟩, _⟩ => hab ⟨h₁, h₂⟩

/-- Matching, when the fields are known -/
def matRest (A : Algo) (s : SigF) (hs : s.WF) {n : Nat} {U : Unks} (Γ a : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) (ha : a.PW U K) (hal : a.Low n)
    (r : Ty) (hr : PWF U K r (.row [])) (hrl : ∀ i ∈ r.unks, i < n) (C : List Ty) (hC : Pats n U K C s.conKinds) :
    Ask n U (ListShape K s.kinds) fun θ g => ∃ L, WFs K L s.kinds ∧ (s.sig.Match K (envOf (Γ.fillIn θ)) (.rcd (r.fillIn θ)) (ownL L) ∧ L.drop s.sig.kinds.length = C.map (fillIn θ)) ∧
      FunFits K (.bind (typesOf s (ownL L)) (Γ.fillIn θ)) (a.fillIn θ) (a.fillIn θ).bigOf s ∧ g = encL L :=
  .list (P₂ := fun θ L g => FunFits K (.bind (typesOf s (ownL L)) (Γ.fillIn θ)) (a.fillIn θ) (a.fillIn θ).bigOf s ∧ g = encL L)
    (matchSig s.sig hs.1 _ hΓ hΓl r hr hrl C hC) (fun r θ θ₂ g he h => by dsimp only; rw [← Den.fill_low he hΓl, ← Den.fill_low he hal]; exact h) fun n₂ U₂ S₂ L _ hS₂ hL =>
  have hΓ₂ := Den.sub_PW hS₂ hΓ hΓl; have hl₂ := Den.sub_low hS₂ hΓl; have ha₂ := Den.sub_PW hS₂ ha hal; have hal₂ := Den.sub_low hS₂ hal
  have hL : Pats n₂ U₂ K L s.kinds := hL
  have hT := typesOf_PW hs hL.own
  Ask.congr (P := fun θ g => FunFits K ((Den.bind (typesOf s (ownL L)) (Γ.fillIn S₂)).fillIn θ) ((a.fillIn S₂).fillIn θ) ((a.fillIn S₂).bigOf.fillIn θ) s ∧ g = encL (L.map (fillIn θ)))
    (fun θ g hθ => by rw [Den.fillIn, typesOf_fill hs hL.own hθ, ← ownL_map, Den.fill_after hS₂ θ hΓ hΓl, ← bigOf_fill, Den.fill_after hS₂ θ ha hal]) <|
  .check (funsA A s _ _ _ ⟨hT.1, hΓ₂⟩ ⟨hT.2, hl₂⟩ ha₂ hal₂ (bigOf_PW ha₂) (bigOf_low hal₂)) (fun θ θ₂ g he h => by rw [← hL.local he]; exact h) fun n₃ U₃ S₃ _ hS₃ =>
  .pure (encL (L.map (fillIn S₃))) ⟨_, rfl, hL.sub hS₃⟩ (hL.sub hS₃).low fun θ g _ => by rw [encL_fill, hL.after hS₃]

def matStep (A : Algo) (s : SigF) (hs : s.WF) {n : Nat} {U : Unks} (Γ a : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) (ha : a.PW U K) (hal : a.Low n) :
    Ask n U (ListShape K s.kinds) fun θ g => ∃ L, WFs K L s.kinds ∧ Typing.mat s K (Γ.fillIn θ) (a.fillIn θ) (ownL L) ∧ g = encL L :=
  match hC : consL a.bigOf s with
  | none => .no fun θ g _ ⟨L, _, h, _⟩ => by
    obtain ⟨r, big, r', h₁, _, _, h₂, _⟩ := mat_iff.mp h
    cases IsMod.big h₁
    rw [bigOf_fill] at h₂
    exact consL_none θ hC (matFuns_iff.mp h₂).1
  | some C =>
  have hCp := consL_pats (bigOf_PW ha) (bigOf_low hal) hC
  have hClen : C.length = s.conKinds.length := hCp.length
  -- the constructors are known; the other abstract types are found by matching
  Ask.congr (P := fun θ g => ∃ r₀ : Ty, r₀.WF K (.row a.bigOf.labels) ∧ (a.fillIn θ).IsMod r₀ (a.fillIn θ).bigOf ∧ ∃ r : Ty, r.WF K (.row []) ∧ LowAt Typing K s.lows r₀ (a.fillIn θ).bigOf r ∧ ∃ L, WFs K L s.kinds ∧
      (s.sig.Match K (envOf (Γ.fillIn θ)) (.rcd r) (ownL L) ∧ L.drop s.sig.kinds.length = C.map (fillIn θ)) ∧
      FunFits K (.bind (typesOf s (ownL L)) (Γ.fillIn θ)) (a.fillIn θ) (a.fillIn θ).bigOf s ∧ g = encL L)
    (fun θ g hθ => by
      -- the end of a list of abstract types
      have tail : ∀ {L : List Ty}, WFs K L s.kinds → (ConFits (a.fillIn θ).bigOf (ownL L) s s.sig.kinds.length ↔ L.drop s.sig.kinds.length = C.map (fillIn θ)) := fun {L} hL => by
        have hlen : L.length = s.sig.kinds.length + s.conKinds.length := by rw [hL.length]; unfold SigF.kinds; simp
        have hd : ∀ j, ownL L (s.sig.kinds.length + j) = ownL (L.drop s.sig.kinds.length) j := fun j => by unfold ownL; simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [bigOf_fill, consL_some θ hC]
        constructor
        · intro h
          refine List.ext_getElem (by simp; omega) fun j h₁ h₂ => ?_
          have := h j (by simpa using h₂)
          rw [hd] at this; unfold ownL at this
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂] using this
        · intro h j _; rw [hd, h]
      constructor
      · rintro ⟨r₀, _, h₁, r, _, h₀, L, hL, ⟨h₂, h₂'⟩, h₃, e⟩
        refine ⟨L, hL, mat_iff.mpr ⟨r₀, _, r, h₁, h₀, h₂, matFuns_iff.mpr ⟨(tail hL).mpr h₂', h₃⟩, fun j hj => ?_⟩, e⟩
        have := hL.length
        unfold ownL; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      · rintro ⟨L, hL, h, e⟩
        obtain ⟨r₀, big, r, h₁, h₀, h₂, h₃, _⟩ := mat_iff.mp h
        cases IsMod.big h₁
        have h₃ := matFuns_iff.mp h₃
        have hw := (Den.IsMod.wf h₁).mp (Den.fill_WF hθ ha)
        exact ⟨r₀, by rw [← bigOf_labels]; exact hw.1, h₁, r, low_WF' hw.2 hw.1 h₀, h₀, L, hL, ⟨h₂, (tail hL).mp h₃.1⟩, h₃.2, e⟩) <|
  AskT.next (P₂ := fun θ r₀ g => ∃ r : Ty, r.WF K (.row []) ∧ LowAt Typing K s.lows r₀ (a.fillIn θ).bigOf r ∧ ∃ L, WFs K L s.kinds ∧
      (s.sig.Match K (envOf (Γ.fillIn θ)) (.rcd r) (ownL L) ∧ L.drop s.sig.kinds.length = C.map (fillIn θ)) ∧
      FunFits K (.bind (typesOf s (ownL L)) (Γ.fillIn θ)) (a.fillIn θ) (a.fillIn θ).bigOf s ∧ g = encL L)
    (modA a.bigOf.labels a ha hal) (fun r θ θ₂ g he h => by dsimp only; rw [← Den.fill_low he hΓl, ← Den.fill_low he hal, ← hCp.local he]; exact h) fun n₁ U₁ S₁ r₀ _ hS₁ hr₀ hrl₀ =>
  have hΓ₁ := Den.sub_PW hS₁ hΓ hΓl; have hl₁ := Den.sub_low hS₁ hΓl; have ha₁ := Den.sub_PW hS₁ ha hal; have hal₁ := Den.sub_low hS₁ hal
  have hC₁ : Pats n₁ U₁ K (C.map (fillIn S₁)) s.conKinds := hCp.sub hS₁
  Ask.congr (P := fun θ g => ∃ r : Ty, r.WF K (.row []) ∧ LowAt Typing K s.lows (r₀.fillIn θ) ((a.fillIn S₁).bigOf.fillIn θ) r ∧ ∃ L, WFs K L s.kinds ∧ (s.sig.Match K (envOf ((Γ.fillIn S₁).fillIn θ)) (.rcd r) (ownL L) ∧
        L.drop s.sig.kinds.length = (C.map (fillIn S₁)).map (fillIn θ)) ∧
      FunFits K (.bind (typesOf s (ownL L)) ((Γ.fillIn S₁).fillIn θ)) ((a.fillIn S₁).fillIn θ) ((a.fillIn S₁).fillIn θ).bigOf s ∧ g = encL L)
    (fun θ g _ => by rw [← bigOf_fill, Den.fill_after hS₁ θ hΓ hΓl, Den.fill_after hS₁ θ ha hal, hCp.after hS₁]) <|
  AskT.next (P₂ := fun θ r g => ∃ L, WFs K L s.kinds ∧ (s.sig.Match K (envOf ((Γ.fillIn S₁).fillIn θ)) (.rcd r) (ownL L) ∧ L.drop s.sig.kinds.length = (C.map (fillIn S₁)).map (fillIn θ)) ∧
      FunFits K (.bind (typesOf s (ownL L)) ((Γ.fillIn S₁).fillIn θ)) ((a.fillIn S₁).fillIn θ) ((a.fillIn S₁).fillIn θ).bigOf s ∧ g = encL L)
    (lowA A s.lows _ r₀ [] (bigOf_PW ha₁) (bigOf_low hal₁) (by rw [List.append_nil, bigOf_labels]; exact hr₀) hrl₀ (by simp))
    (fun r θ θ₂ g he h => by dsimp only; rw [← Den.fill_low he hl₁, ← Den.fill_low he hal₁, ← hC₁.local he]; exact h) fun n₂ U₂ S₂ r _ hS₂ hr hrl =>
  (matRest A s hs _ _ (Den.sub_PW hS₂ hΓ₁ hl₁) (Den.sub_low hS₂ hl₁) (Den.sub_PW hS₂ ha₁ hal₁) (Den.sub_low hS₂ hal₁) r hr hrl _ (hC₁.sub hS₂)).congr fun θ g _ => by
    rw [Den.fill_after hS₂ θ hΓ₁ hl₁, Den.fill_after hS₂ θ ha₁ hal₁, hC₁.after hS₂]

end

/-! ## The rules -/

/-- `d` must be a small type. -/
def Ask.small {n : Nat} {U : Unks} {O : Shape} {P₂ : (Nat → Ty) → Ty → Den → Prop} (d : Den) (k : ∀ t, d = .sm t → Ask n U O fun θ => P₂ θ (t.fillIn θ)) :
    Ask n U O fun θ g => ∃ t, d.fillIn θ = .sm t ∧ P₂ θ t g :=
  match d, k with
  | .sm t, k => (k t rfl).congr fun θ g _ => ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩
  | .tc _ _, _ | .mod _ _, _ | .fct _ _ _, _ | .poly _ _ _, _ | .nil, _ | .tail _, _ | .bind _ _, _ | .field _ _ _, _ => .no fun θ g _ ⟨_, e, _⟩ => by cases e

/-- Abstract types made before -/
def AskR.prepend {n : Nat} {U : Unks} {K : List Kind} (ms : List Kind) {Q : QuestR} (r : AskR n U (HasShape (K ++ ms)) Q) :
    AskR n U (HasShape K) fun θ ns d => ∃ ns', ns = ms ++ ns' ∧ Q θ ns' d :=
  r.map fun r => ⟨ms ++ r.ns, (show Ans n U (DenShape (K ++ (ms ++ r.ns))) _ from (List.append_assoc K ms r.ns) ▸ r.ans).congr fun θ g _ =>
      ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, e, h⟩ => by rw [List.append_cancel_left e]; exact h⟩,
    fun θ ns d hθ ⟨ns', e, h⟩ => by rw [e, r.uniq θ ns' d hθ h]⟩

section
variable {n : Nat} {U : Unks} {K : List Kind}

theorem PW_nil {d : Den} (h : d.PW U K) : d.PW U (K ++ []) := by rw [List.append_nil]; exact h

theorem PW_un {d : Den} (h : d.PW U (K ++ [])) : d.PW U K := by rw [List.append_nil] at h; exact h

/-- The expression makes no abstract types. -/
def AskR.plain {P : (Nat → Ty) → Den → Prop} (a : Ask n U (DenShape K) P) : AskR n U (HasShape K) fun θ ns d => ns = [] ∧ P θ d :=
  .const [] (show Ask n U (DenShape (K ++ [])) P from (List.append_nil K).symm ▸ a)

def varA (A : Algo) (x : Nat) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) : AskR n U (HasShape K) fun θ ns d => Typing.has (.var x) K (Γ.fillIn θ) ns d :=
  match hE : Γ.get x with
  | none => .no fun θ ns d _ h => by obtain ⟨_, E, h, _⟩ := has_iff.mp h; rw [get_fill, hE] at h; cases h
  | some E =>
    have hg : ∀ θ, (Γ.fillIn θ).get x = some (E.fillIn θ) := fun θ => by rw [get_fill, hE]; rfl
    have hEp := get_PW hΓ hE; have hEl := get_low hΓl hE
    AskR.congr (Q := fun θ ns d => ns = [] ∧ Used K (E.fillIn θ) d)
      (fun θ ns d _ => ⟨fun ⟨h, h'⟩ => has_iff.mpr ⟨h, _, hg θ, h'⟩, fun h => by obtain ⟨h, E', h₁, h'⟩ := has_iff.mp h; rw [hg θ] at h₁; cases h₁; exact ⟨h, h'⟩⟩) <|
    .plain <| useA A E hEp hEl

theorem refT_PWF {U : Unks} {K : List Kind} {a : Ty} (h : PWF U K a .ty) : PWF U K (refT a) .ty := by
  simp [refT, PWF, h, Ty.Above, show ("get" : String) < "set" by decide]

theorem refT_unks {a : Ty} {i : Nat} (h : i ∈ (refT a).unks) : i ∈ a.unks := by simpa [refT, Ty.unks] using h

def lamA (A : Algo) (e : ExpF) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) : AskR n U (HasShape K) fun θ ns d => Typing.has (.lam e) K (Γ.fillIn θ) ns d :=
  AskR.congr (Q := fun θ ns d => ns = [] ∧ ∃ a : Ty, a.WF K .ty ∧ ∃ ms b, Typing.has e K (.bind (.sm a) (Γ.fillIn θ)) ms b ∧ b.WF K ∧ ∃ t, b = .sm t ∧ d = .sm (.arr a t))
    (fun θ ns d _ => by
      constructor
      · rintro ⟨rfl, a, ha, ms, _, h, hb, t, rfl, rfl⟩; exact has_iff.mpr ⟨rfl, a, t, ms, rfl, ha, h, hb⟩
      · intro h; obtain ⟨rfl, a, t, ms, rfl, ha, h, hb⟩ := has_iff.mp h; exact ⟨rfl, a, ha, ms, _, h, hb, t, rfl, rfl⟩) <|
  .plain <| Ask.fresh (P₂ := fun θ a d => ∃ ms b, Typing.has e K (.bind (.sm a) (Γ.fillIn θ)) ms b ∧ b.WF K ∧ ∃ t, b = .sm t ∧ d = .sm (.arr a t)) K .ty
    (fun a θ θ₂ g he h => by dsimp only; rw [← Den.fill_low he hΓl]; exact h) fun n₁ U₁ S₁ a _ hS₁ ha hal =>
  have hB : (Den.bind (.sm a) (Γ.fillIn S₁)).PW U₁ K := ⟨ha, Den.sub_PW hS₁ hΓ hΓl⟩
  have hBl : (Den.bind (.sm a) (Γ.fillIn S₁)).Low n₁ := ⟨hal, Den.sub_low hS₁ hΓl⟩
  Ask.congr (P := fun θ d => ∃ ms b, Typing.has e K ((Den.bind (.sm a) (Γ.fillIn S₁)).fillIn θ) ms b ∧ b.WF K ∧ ∃ t, b = .sm t ∧ d = .sm (.arr (a.fillIn θ) t))
    (fun θ g _ => by rw [Den.fillIn, Den.fill_after hS₁ θ hΓ hΓl]; rfl) <|
  AskR.thenA (P₂ := fun θ _ b d => b.WF K ∧ ∃ t, b = .sm t ∧ d = .sm (.arr (a.fillIn θ) t)) (A.has e K _ hB hBl) (fun _ b θ θ₂ g he h => by dsimp only; rw [← fill_low hal he]; exact h)
    fun ms n₂ U₂ S₂ b _ hS₂ hb hbl =>
  have ha₂ := sub_PWF hS₂ ha hal; have hal₂ := sub_low hS₂ hal
  Ask.congr (P := fun θ d => (b.fillIn θ).WF K ∧ ∃ t, b.fillIn θ = .sm t ∧ d = .sm (.arr ((a.fillIn S₂).fillIn θ) t))
    (fun θ g _ => by rw [Ans.fill_after (n' := n₂) (fun i hi => (hS₂ i hi).1) θ ha hal]) <|
  .down (P₂ := fun θ b d => ∃ t, b = .sm t ∧ d = .sm (.arr ((a.fillIn S₂).fillIn θ) t)) b (List.prefix_append K ms) hb hbl (fun _ θ θ₂ g he h => by dsimp only; rw [← fill_low hal₂ he]; exact h)
    fun n₃ U₃ S₃ b _ hS₃ hb hbl =>
  .small (P₂ := fun θ t d => d = .sm (.arr ((a.fillIn S₂).fillIn (Principal.after n₂ U₂ S₃ θ)) t)) b fun t et =>
  .pure (.sm (.arr ((a.fillIn S₂).fillIn S₃) t)) ⟨sub_PWF hS₃ ha₂ hal₂, by subst et; exact hb⟩ (fun i hi => (List.mem_append.mp hi).elim (sub_low hS₃ hal₂ i) (by subst et; exact hbl i))
    fun θ g _ => by rw [← Ans.fill_after (n' := n₃) (fun i hi => (hS₃ i hi).1) θ ha₂ hal₂]; rfl

def refA (A : Algo) (e : ExpF) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) : AskR n U (HasShape K) fun θ ns d => Typing.has (.ref e) K (Γ.fillIn θ) ns d :=
  AskR.congr (Q := fun θ ns d => ns = [] ∧ ∃ ms b, Typing.has e K (Γ.fillIn θ) ms b ∧ b.WF K ∧ ∃ t, b = .sm t ∧ d = .sm (refT t))
    (fun θ ns d _ => by
      constructor
      · rintro ⟨rfl, ms, _, h, hb, t, rfl, rfl⟩; exact has_iff.mpr ⟨rfl, t, ms, rfl, h, hb⟩
      · intro h; obtain ⟨rfl, t, ms, rfl, h, hb⟩ := has_iff.mp h; exact ⟨rfl, ms, _, h, hb, t, rfl, rfl⟩) <|
  .plain <| AskR.thenA (P₂ := fun _ _ b d => b.WF K ∧ ∃ t, b = .sm t ∧ d = .sm (refT t)) (A.has e K _ hΓ hΓl) (fun _ _ _ _ _ _ h => h)
    fun ms n₂ U₂ S₂ b _ _ hb hbl =>
  .down (P₂ := fun _ b d => ∃ t, b = .sm t ∧ d = .sm (refT t)) b (List.prefix_append K ms) hb hbl (fun _ _ _ _ _ h => h)
    fun n₃ U₃ S₃ b _ _ hb hbl =>
  .small (P₂ := fun _ t d => d = .sm (refT t)) b fun t et =>
  .pure (.sm (refT t)) (refT_PWF (by subst et; exact hb)) (fun i hi => by subst et; exact hbl i (refT_unks hi))
    fun θ g _ => by rw [Den.fillIn, refT_fillIn]

def appA (A : Algo) (f e : ExpF) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) : AskR n U (HasShape K) fun θ ns d => Typing.has (.app f e) K (Γ.fillIn θ) ns d :=
  let Q : Den → Den → QuestR := fun Γ F _ ns d => (ns = [] ∧ ∃ t, F = .sm t ∧ ∃ a b : Ty, a.WF K .ty ∧ b.WF K .ty ∧ t = .arr a b ∧ ∃ ms' a', Typing.has e K Γ ms' a' ∧ a' = .sm a ∧ d = .sm b) ∨
    ∃ ms' a, Typing.has e K Γ ms' a ∧ a.WF K ∧ Call Typing F K a ns d
  AskR.congr (Q := fun θ ns d => ∃ ms F, Typing.has f K (Γ.fillIn θ) ms F ∧ F.WF K ∧ Q (Γ.fillIn θ) F θ ns d)
    (fun θ ns d _ => by
      constructor
      · rintro ⟨ms, F, h, hF, ⟨rfl, _, rfl, a, b, ha, hb, rfl, ms', _, h', rfl, rfl⟩ | ⟨ms', a, h', ha, hc⟩⟩
        · exact has_iff.mpr (.inl ⟨rfl, a, b, ms, ms', rfl, h, ⟨ha, hb⟩, h'⟩)
        · exact has_iff.mpr (.inr ⟨F, a, ms, ms', h, hF, h', ha, hc⟩)
      · intro h
        rcases has_iff.mp h with ⟨rfl, a, b, ms, ms', rfl, h, hw, h'⟩ | ⟨F, a, ms, ms', h, hF, h', ha, hc⟩
        · exact ⟨ms, _, h, hw, .inl ⟨rfl, _, rfl, a, b, hw.1, hw.2, rfl, ms', _, h', rfl, rfl⟩⟩
        · exact ⟨ms, F, h, hF, .inr ⟨ms', a, h', ha, hc⟩⟩) <|
  .andThen (P₂ := fun θ _ F ns d => F.WF K ∧ Q (Γ.fillIn θ) F θ ns d) (A.has f K Γ hΓ hΓl) (fun _ F θ θ₂ ns g he h => by simp only [Q] at h ⊢; rw [← Den.fill_low he hΓl]; exact h)
    fun ms n₁ U₁ S₁ F _ hS₁ hF hFl =>
  have hΓ₁ := Den.sub_PW hS₁ hΓ hΓl; have hl₁ := Den.sub_low hS₁ hΓl
  AskR.congr (Q := fun θ ns d => (F.fillIn θ).WF K ∧ Q ((Γ.fillIn S₁).fillIn θ) (F.fillIn θ) θ ns d) (fun θ ns d _ => by rw [Den.fill_after hS₁ θ hΓ hΓl]) <|
  .down (P₂ := fun θ F ns d => Q ((Γ.fillIn S₁).fillIn θ) F θ ns d) F (List.prefix_append K ms) hF hFl (fun F θ θ₂ ns g he h => by simp only [Q] at h ⊢; rw [← Den.fill_low he hl₁]; exact h)
    fun n₂ U₂ S₂ F _ hS₂ hF hFl =>
  have hΓ₂ := Den.sub_PW hS₂ hΓ₁ hl₁; have hl₂ := Den.sub_low hS₂ hl₁
  AskR.congr (Q := fun θ ns d => Q (((Γ.fillIn S₁).fillIn S₂).fillIn θ) (F.fillIn θ) θ ns d) (fun θ ns d _ => by rw [Den.fill_after hS₂ θ hΓ₁ hl₁]) <|
  match F, hF, hFl with
  | .sm t, ht, htl =>
    AskR.congr (Q := fun θ ns d => ns = [] ∧ ∃ a b : Ty, a.WF K .ty ∧ b.WF K .ty ∧ t.fillIn θ = .arr a b ∧
        ∃ ms' a', Typing.has e K (((Γ.fillIn S₁).fillIn S₂).fillIn θ) ms' a' ∧ a' = .sm a ∧ d = .sm b)
      (fun θ ns d _ => by
        constructor
        · rintro ⟨rfl, h⟩; exact .inl ⟨rfl, _, rfl, h⟩
        · rintro (⟨rfl, _, e', h⟩ | ⟨_, _, _, _, _, _, _, e', _⟩)
          · cases e'; exact ⟨rfl, h⟩
          · cases e') <|
    .plain <| Ask.expect (P₂ := fun θ a b d => ∃ ms' a', Typing.has e K (((Γ.fillIn S₁).fillIn S₂).fillIn θ) ms' a' ∧ a' = .sm a ∧ d = .sm b) K K .ty .ty .ty t .arr .arr ht htl
      (fun _ _ _ h h' => ⟨h, h'⟩) (fun _ _ _ h => List.mem_append.mp h) (fun _ _ _ => rfl) (fun a b θ θ₂ g he h => by dsimp only; rw [← Den.fill_low he hl₂]; exact h) fun n₃ U₃ S₃ a b _ hS₃ ha hb hal hbl =>
    have hΓ₃ := Den.sub_PW hS₃ hΓ₂ hl₂; have hl₃ := Den.sub_low hS₃ hl₂
    Ask.congr (P := fun θ d => ∃ ms' a', Typing.has e K ((((Γ.fillIn S₁).fillIn S₂).fillIn S₃).fillIn θ) ms' a' ∧ a' = .sm (a.fillIn θ) ∧ d = .sm (b.fillIn θ))
      (fun θ g _ => by rw [Den.fill_after hS₃ θ hΓ₂ hl₂]) <|
    AskR.thenA (P₂ := fun θ _ a' d => a' = .sm (a.fillIn θ) ∧ d = .sm (b.fillIn θ)) (A.has e K _ hΓ₃ hl₃)
      (fun _ a' θ θ₂ g he h => by dsimp only; rw [← fill_low hal he, ← fill_low hbl he]; exact h) fun ms' n₄ U₄ S₄ a' _ hS₄ ha' hal' =>
    Ask.congr (P := fun θ d => ∃ t', a'.fillIn θ = .sm t' ∧ t' = (a.fillIn S₄).fillIn θ ∧ d = .sm ((b.fillIn S₄).fillIn θ))
      (fun θ g _ => by
        rw [Ans.fill_after (n' := n₄) (fun i hi => (hS₄ i hi).1) θ ha hal, Ans.fill_after (n' := n₄) (fun i hi => (hS₄ i hi).1) θ hb hbl]
        exact ⟨fun ⟨_, e, rfl, h⟩ => ⟨e, h⟩, fun ⟨e, h⟩ => ⟨_, e, rfl, h⟩⟩) <|
    .small (P₂ := fun θ t' d => t' = (a.fillIn S₄).fillIn θ ∧ d = .sm ((b.fillIn S₄).fillIn θ)) a' fun t' et =>
    have hb₄ := sub_PWF hS₄ hb hbl; have hbl₄ := sub_low hS₄ hbl
    .check (AskC.eq (K := K ++ ms') (κ := .ty) t' (a.fillIn S₄) (by subst et; exact ha') ((sub_PWF hS₄ ha hal).of_prefix (List.prefix_append _ _)) (by subst et; exact hal') (sub_low hS₄ hal))
      (fun θ θ₂ g he h => by rw [← fill_low hbl₄ he]; exact h) fun n₅ U₅ S₅ _ hS₅ =>
    .pure (.sm ((b.fillIn S₄).fillIn S₅)) (sub_PWF hS₅ hb₄ hbl₄) (sub_low hS₅ hbl₄) fun θ g _ => by
      rw [← Ans.fill_after (n' := n₅) (fun i hi => (hS₅ i hi).1) θ hb₄ hbl₄]; rfl
  | .fct s e₀ Γ₀, hF, hFl =>
    AskR.congr (Q := fun θ ns d => ∃ ms' a, Typing.has e K (((Γ.fillIn S₁).fillIn S₂).fillIn θ) ms' a ∧ a.WF K ∧ Call Typing ((Den.fct s e₀ Γ₀).fillIn θ) K a ns d)
      (fun θ ns d _ => ⟨.inr, fun h => h.resolve_left fun ⟨_, _, e', _⟩ => by cases e'⟩) <|
    .andThen (P₂ := fun θ _ a ns d => a.WF K ∧ Call Typing ((Den.fct s e₀ Γ₀).fillIn θ) K a ns d) (A.has e K _ hΓ₂ hl₂)
      (fun _ a θ θ₂ ns g he h => by dsimp only; rw [← Den.fill_low (d := .fct s e₀ Γ₀) he hFl]; exact h) fun ms' n₃ U₃ S₃ a _ hS₃ ha hal =>
    have hF₃ := Den.sub_PW hS₃ hF hFl; have hFl₃ := Den.sub_low hS₃ hFl
    AskR.congr (Q := fun θ ns d => (a.fillIn θ).WF K ∧ Call Typing (((Den.fct s e₀ Γ₀).fillIn S₃).fillIn θ) K (a.fillIn θ) ns d) (fun θ ns d _ => by rw [Den.fill_after hS₃ θ hF hFl]) <|
    .down (P₂ := fun θ a ns d => Call Typing (((Den.fct s e₀ Γ₀).fillIn S₃).fillIn θ) K a ns d) a (List.prefix_append K ms') ha hal
      (fun a θ θ₂ ns g he h => by dsimp only; rw [← Den.fill_low he hFl₃]; exact h) fun n₄ U₄ S₄ a _ hS₄ ha hal =>
    (callA A _ a (Den.sub_PW hS₄ hF₃ hFl₃) (Den.sub_low hS₄ hFl₃) ha hal).congr fun θ ns d _ => by rw [Den.fill_after hS₄ θ hF₃ hFl₃]
  | .tc _ _, _, _ | .mod _ _, _, _ | .poly _ _ _, _, _ | .nil, _, _ | .tail _, _, _ | .bind _ _, _, _ | .field _ _ _, _, _ => .no fun θ ns d _ h => by
      rcases h with ⟨_, _, e', _⟩ | ⟨_, _, _, _, _, _, _, e', _⟩ <;> cases e'

/-- An expression that must be a module in scope `K`, and what to do with it. The new abstract types are forgotten. -/
def moduleA (A : Algo) (e : ExpF) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) {O : Shape} (Q : Den → Den → Den → Prop)
    (k : ∀ n' U' S m, n ≤ n' → IsSub n U n' U' S → Den.PW U' K m → m.Low n' → Ask n' U' O fun θ' => Q (Γ.fillIn (Principal.after n U S θ')) (m.fillIn θ')) :
    Ask n U O fun θ d => ∃ ms m, Typing.has e K (Γ.fillIn θ) ms m ∧ m.WF K ∧ Q (Γ.fillIn θ) m d :=
  AskR.thenA (P₂ := fun θ _ m d => m.WF K ∧ Q (Γ.fillIn θ) m d) (A.has e K Γ hΓ hΓl) (fun _ m θ θ₂ g he h => by dsimp only; rw [← Den.fill_low he hΓl]; exact h) fun ms n₁ U₁ S₁ m hn₁ hS₁ hm hml =>
  have hΓ₁ := Den.sub_PW hS₁ hΓ hΓl; have hl₁ := Den.sub_low hS₁ hΓl
  Ask.congr (P := fun θ d => (m.fillIn θ).WF K ∧ Q ((Γ.fillIn S₁).fillIn θ) (m.fillIn θ) d) (fun θ g _ => by rw [Den.fill_after hS₁ θ hΓ hΓl]) <|
  .down (P₂ := fun θ m d => Q ((Γ.fillIn S₁).fillIn θ) m d) m (List.prefix_append K ms) hm hml (fun m θ θ₂ g he h => by dsimp only; rw [← Den.fill_low he hl₁]; exact h) fun n₂ U₂ S₂ m hn₂ hS₂ hm hml =>
  (k n₂ U₂ (fun i => (S₁ i).fillIn S₂) m (Nat.le_trans hn₁ hn₂) (fun i hi => ⟨sub_PWF hS₂ (hS₁ i hi).1 (hS₁ i hi).2, sub_low hS₂ (hS₁ i hi).2⟩) hm hml).congr fun θ g _ => by
    have : Γ.fillIn (Principal.after n U (fun i => (S₁ i).fillIn S₂) θ) = (Γ.fillIn S₁).fillIn (Principal.after n₁ U₁ S₂ θ) := by
      rw [Den.fill_after hS₁ _ hΓ hΓl]
      refine Den.fill_low (fun i hi => ?_) hΓl
      rw [after_eq i hi, after_eq i hi]; exact Ans.fill_after (n' := n₂) (fun i hi => (hS₂ i hi).1) θ (hS₁ i hi).1 (hS₁ i hi).2
    rw [this]

def Den.isSm : Den → Bool
  | .sm _ => true
  | _ => false

theorem isSm_fill (θ : Nat → Ty) (d : Den) : (d.fillIn θ).IsSmall ↔ d.isSm = true := by cases d <;> simp [Den.fillIn, Den.IsSmall, Den.isSm]


def extA (A : Algo) (e : ExpF) (l : String) (e' : ExpF) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) : AskR n U (HasShape K) fun θ ns d => Typing.has (.ext e l e') K (Γ.fillIn θ) ns d :=
  let R : Den → Den → Ty → Den → Prop := fun Γ m r d => l ∉ m.bigOf.labels ∧ ∃ ms' a, Typing.has e' K Γ ms' a ∧ a.WF K ∧
    ((∃ t, a = .sm t ∧ d.IsMod (r.insert l t) m.bigOf) ∨ (¬ a.IsSmall ∧ d.IsMod r (.field l a m.bigOf)))
  AskR.congr (Q := fun θ ns d => ns = [] ∧ ∃ ms m, Typing.has e K (Γ.fillIn θ) ms m ∧ m.WF K ∧ ∃ r : Ty, r.WF K (.row (l :: m.bigOf.labels)) ∧ m.IsMod r m.bigOf ∧ R (Γ.fillIn θ) m r d)
    (fun θ ns d _ => by
      constructor
      · rintro ⟨rfl, ms, m, h, hw, r, hr, hm, hl, ms', a, h', ha, hd⟩
        exact has_iff.mpr ⟨rfl, m, r, _, a, ms, ms', h, hm, hw, hr, hl, h', ha, hd⟩
      · intro h
        obtain ⟨rfl, m, r, big, a, ms, ms', h, hm, hw, hr, hl, h', ha, hd⟩ := has_iff.mp h
        cases IsMod.big hm
        exact ⟨rfl, ms, m, h, hw, r, hr, hm, hl, ms', a, h', ha, hd⟩) <|
  .plain <| moduleA A e Γ hΓ hΓl (fun Γ m d => ∃ r : Ty, r.WF K (.row (l :: m.bigOf.labels)) ∧ m.IsMod r m.bigOf ∧ R Γ m r d) fun n₁ U₁ S₁ m _ hS₁ hm hml =>
  have hΓ₁ := Den.sub_PW hS₁ hΓ hΓl; have hl₁ := Den.sub_low hS₁ hΓl
  Ask.congr (P := fun θ d => ∃ r : Ty, r.WF K (.row (l :: m.bigOf.labels)) ∧ (m.fillIn θ).IsMod r (m.fillIn θ).bigOf ∧ R ((Γ.fillIn S₁).fillIn θ) (m.fillIn θ) r d)
    (fun θ g _ => by rw [Den.fill_after hS₁ θ hΓ hΓl, bigOf_labels]) <|
  AskT.next (P₂ := fun θ r d => R ((Γ.fillIn S₁).fillIn θ) (m.fillIn θ) r d) (modA (l :: m.bigOf.labels) m hm hml)
    (fun r θ θ₂ g he h => by simp only [R] at h ⊢; rw [← Den.fill_low he hl₁, ← Den.fill_low he hml]; exact h) fun n₂ U₂ S₂ r _ hS₂ hr hrl =>
  if hl : l ∈ m.bigOf.labels then .no fun θ g _ h => h.1 (by rw [bigOf_labels]; exact hl) else
  have hΓ₂ := Den.sub_PW hS₂ hΓ₁ hl₁; have hl₂ := Den.sub_low hS₂ hl₁; have hm₂ := Den.sub_PW hS₂ hm hml; have hml₂ := Den.sub_low hS₂ hml
  Ask.congr (P := fun θ d => ∃ ms' a, Typing.has e' K (((Γ.fillIn S₁).fillIn S₂).fillIn θ) ms' a ∧ a.WF K ∧ ((∃ t, a = .sm t ∧ d.IsMod ((r.fillIn θ).insert l t) ((m.fillIn S₂).fillIn θ).bigOf) ∨
        (¬ a.IsSmall ∧ d.IsMod (r.fillIn θ) (.field l a ((m.fillIn S₂).fillIn θ).bigOf))))
    (fun θ g _ => by simp only [R]; rw [Den.fill_after hS₂ θ hΓ₁ hl₁, Den.fill_after hS₂ θ hm hml, bigOf_labels]; simp [hl]) <|
  AskR.thenA (P₂ := fun θ _ a d => a.WF K ∧ ((∃ t, a = .sm t ∧ d.IsMod ((r.fillIn θ).insert l t) ((m.fillIn S₂).fillIn θ).bigOf) ∨
        (¬ a.IsSmall ∧ d.IsMod (r.fillIn θ) (.field l a ((m.fillIn S₂).fillIn θ).bigOf)))) (A.has e' K _ hΓ₂ hl₂)
    (fun _ a θ θ₂ g he h => by dsimp only; rw [← fill_low hrl he, ← Den.fill_low he hml₂]; exact h) fun ms' n₃ U₃ S₃ a _ hS₃ ha hal =>
  have hr₃ := sub_PWF hS₃ hr hrl; have hrl₃ := sub_low hS₃ hrl; have hm₃ := Den.sub_PW hS₃ hm₂ hml₂; have hml₃ := Den.sub_low hS₃ hml₂
  Ask.congr (P := fun θ d => (a.fillIn θ).WF K ∧ ((∃ t, a.fillIn θ = .sm t ∧ d.IsMod (((r.fillIn S₃).fillIn θ).insert l t) (((m.fillIn S₂).fillIn S₃).fillIn θ).bigOf) ∨
        (¬ (a.fillIn θ).IsSmall ∧ d.IsMod ((r.fillIn S₃).fillIn θ) (.field l (a.fillIn θ) (((m.fillIn S₂).fillIn S₃).fillIn θ).bigOf))))
    (fun θ g _ => by rw [Ans.fill_after (n' := n₃) (fun i hi => (hS₃ i hi).1) θ hr hrl, Den.fill_after hS₃ θ hm₂ hml₂]) <|
  .down (P₂ := fun θ a d => (∃ t, a = .sm t ∧ d.IsMod (((r.fillIn S₃).fillIn θ).insert l t) (((m.fillIn S₂).fillIn S₃).fillIn θ).bigOf) ∨
        (¬ a.IsSmall ∧ d.IsMod ((r.fillIn S₃).fillIn θ) (.field l a (((m.fillIn S₂).fillIn S₃).fillIn θ).bigOf))) a (List.prefix_append K ms') ha hal
    (fun a θ θ₂ g he h => by dsimp only; rw [← fill_low hrl₃ he, ← Den.fill_low he hml₃]; exact h) fun n₄ U₄ S₄ a _ hS₄ ha hal =>
  have hr₄ := sub_PWF hS₄ hr₃ hrl₃; have hrl₄ := sub_low hS₄ hrl₃; have hm₄ := bigOf_PW (Den.sub_PW hS₄ hm₃ hml₃); have hml₄ := bigOf_low (Den.sub_low hS₄ hml₃)
  let b := (((m.fillIn S₂).fillIn S₃).fillIn S₄).bigOf
  have eb : b.labels = m.bigOf.labels := by simp only [b]; rw [bigOf_labels, bigOf_labels, bigOf_labels]
  Ask.congr (P := fun θ d => (∃ t, a.fillIn θ = .sm t ∧ d.IsMod ((((r.fillIn S₃).fillIn S₄).fillIn θ).insert l t) (b.fillIn θ)) ∨
        (¬ (a.fillIn θ).IsSmall ∧ d.IsMod (((r.fillIn S₃).fillIn S₄).fillIn θ) (.field l (a.fillIn θ) (b.fillIn θ))))
    (fun θ g _ => by rw [Ans.fill_after (n' := n₄) (fun i hi => (hS₄ i hi).1) θ hr₃ hrl₃, ← bigOf_fill, Den.fill_after hS₄ θ hm₃ hml₃]) <|
  if hs : a.isSm then
    Ask.congr (P := fun θ d => ∃ t, a.fillIn θ = .sm t ∧ d.IsMod ((((r.fillIn S₃).fillIn S₄).fillIn θ).insert l t) (b.fillIn θ))
      (fun θ g _ => ⟨.inl, fun h => h.resolve_right fun h => h.1 ((isSm_fill θ a).mpr hs)⟩) <|
    .small (P₂ := fun θ t d => d.IsMod ((((r.fillIn S₃).fillIn S₄).fillIn θ).insert l t) (b.fillIn θ)) a fun t et =>
    .pure (mkMod (.cons l t ((r.fillIn S₃).fillIn S₄)) b) (mkMod_PW ⟨by rw [eb]; exact hl, by subst et; exact ha, by rw [eb]; exact hr₄⟩ hm₄)
      (mkMod_low (fun i hi => (List.mem_append.mp hi).elim (by subst et; exact hal i) (hrl₄ i)) hml₄) fun θ g _ => by rw [isMod_iff, mkMod_fill]; rfl
  else
    .pure (.mod ((r.fillIn S₃).fillIn S₄) (.field l a b)) ⟨by simp only [Den.labels]; rw [eb]; exact hr₄, by rw [eb]; exact hl, ha, hm₄⟩ ⟨hrl₄, hal, hml₄⟩ fun θ g _ => by
      rw [isMod_iff]
      exact ⟨fun h => h.elim (fun ⟨t, e, _⟩ => absurd ((isSm_fill θ a).mp (by rw [e]; trivial)) hs) (·.2), fun h => .inr ⟨fun h => hs ((isSm_fill θ a).mp h), h⟩⟩

theorem without_fillD (θ : Nat → Ty) (l : String) : ∀ b : Den, (b.fillIn θ).without l = (b.without l).fillIn θ
  | .field l' d b => by by_cases e : l = l' <;> simp [Den.fillIn, Den.without, e, without_fillD θ l b]
  | .sm _ | .tc _ _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .tail _ | .bind _ _ => rfl

theorem without_PWD {l : String} : ∀ {b : Den}, b.PW U K → (b.without l).PW U K
  | .field m d b, h => by
    by_cases e : l = m
    · simp only [Den.without, e, ite_true]; exact h.2.2
    · simp only [Den.without, e, ite_false]; exact ⟨fun h' => h.1 (Den.without_labels h'), h.2.1, without_PWD h.2.2⟩
  | .sm _, h | .tc _ _, h | .mod _ _, h | .fct _ _ _, h | .poly _ _ _, h | .nil, h | .tail _, h | .bind _ _, h => h

theorem without_lowD {l : String} : ∀ {b : Den}, b.Low n → (b.without l).Low n
  | .field m d b, h => by
    by_cases e : l = m
    · simp only [Den.without, e, ite_true]; exact h.2
    · simp only [Den.without, e, ite_false]; exact ⟨h.1, without_lowD h.2⟩
  | .sm _, h | .tc _ _, h | .mod _ _, h | .fct _ _ _, h | .poly _ _ _, h | .nil, h | .tail _, h | .bind _ _, h => h

def dropA (A : Algo) (e : ExpF) (l : String) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) : AskR n U (HasShape K) fun θ ns d => Typing.has (.drop e l) K (Γ.fillIn θ) ns d :=
  let R : Den → Ty → Den → Prop := fun m r d => (∃ t r', r = r'.insert l t ∧ r'.WF K (.row (l :: m.bigOf.labels)) ∧ t.WF K .ty ∧ d.IsMod r' m.bigOf) ∨
    ((m.bigOf.look l).isSome ∧ d.IsMod r (m.bigOf.without l))
  AskR.congr (Q := fun θ ns d => ns = [] ∧ ∃ ms m, Typing.has e K (Γ.fillIn θ) ms m ∧ m.WF K ∧ ∃ r : Ty, r.WF K (.row m.bigOf.labels) ∧ m.IsMod r m.bigOf ∧ R m r d)
    (fun θ ns d _ => by
      constructor
      · rintro ⟨rfl, ms, m, h, hw, r, hr, hm, hd⟩; exact has_iff.mpr ⟨rfl, m, r, _, ms, h, hm, hw, hd⟩
      · intro h
        obtain ⟨rfl, m, r, big, ms, h, hm, hw, hd⟩ := has_iff.mp h
        cases IsMod.big hm
        exact ⟨rfl, ms, m, h, hw, r, ((Den.IsMod.wf hm).mp hw).1, hm, hd⟩) <|
  .plain <| moduleA A e Γ hΓ hΓl (fun _ m d => ∃ r : Ty, r.WF K (.row m.bigOf.labels) ∧ m.IsMod r m.bigOf ∧ R m r d) fun n₁ U₁ S₁ m _ hS₁ hm hml =>
  Ask.congr (P := fun θ d => ∃ r : Ty, r.WF K (.row m.bigOf.labels) ∧ (m.fillIn θ).IsMod r (m.fillIn θ).bigOf ∧ R (m.fillIn θ) r d) (fun θ g _ => by rw [bigOf_labels]) <|
  AskT.next (P₂ := fun θ r d => R (m.fillIn θ) r d) (modA m.bigOf.labels m hm hml) (fun r θ θ₂ g he h => by simp only [R] at h ⊢; rw [← Den.fill_low he hml]; exact h) fun n₂ U₂ S₂ r _ hS₂ hr hrl =>
  have hm₂ := bigOf_PW (Den.sub_PW hS₂ hm hml); have hml₂ := bigOf_low (Den.sub_low hS₂ hml)
  let b := (m.fillIn S₂).bigOf
  have eb : b.labels = m.bigOf.labels := bigOf_labels S₂ m
  Ask.congr (P := fun θ d => (∃ t r', r.fillIn θ = r'.insert l t ∧ r'.WF K (.row (l :: b.labels)) ∧ t.WF K .ty ∧ d.IsMod r' (b.fillIn θ)) ∨ ((b.look l).isSome ∧ d.IsMod (r.fillIn θ) ((b.without l).fillIn θ)))
    (fun θ g _ => by
      simp only [R]
      rw [← Den.fill_after hS₂ θ hm hml, bigOf_fill, ← without_fillD, look_fillD, Den.fillIn_labels, Option.isSome_map]) <|
  if hs : (b.look l).isSome then
    .pure (mkMod r (b.without l)) (mkMod_PW (hr.mono_row fun l' h => by rw [← eb]; exact Den.without_labels h) (without_PWD hm₂)) (mkMod_low hrl (without_lowD hml₂)) fun θ g hθ => by
      rw [isMod_iff, mkMod_fill]
      refine ⟨fun h => h.elim (fun ⟨t, r', e, hr', _⟩ => ?_) (·.2), fun h => .inr ⟨hs, h⟩⟩
      have hw := fillIn_WF hθ hr
      have h₀ := look_of_WF hw (by rw [← eb]; exact Den.mem_labels.mp hs)
      rw [e, look_insert (look_of_WF hr' List.mem_cons_self)] at h₀; cases h₀
  else
    have hl : l ∉ b.labels := fun h => hs (Den.mem_labels.mpr h)
    Ask.congr (P := fun θ d => ∃ t r' : Ty, t.WF K .ty ∧ r'.WF K (.row (l :: b.labels)) ∧ r.fillIn θ = r'.insert l t ∧ d = mkMod r' (b.fillIn θ))
      (fun θ g _ => ⟨fun ⟨t, r', ht, hr', e, h⟩ => .inl ⟨t, r', e, hr', ht, isMod_iff.mpr h⟩, fun h => h.elim (fun ⟨t, r', e, hr', ht, h⟩ => ⟨t, r', ht, hr', e, isMod_iff.mp h⟩) fun h => absurd h.1 hs⟩) <|
    .expect (P₂ := fun θ _ r' d => d = mkMod r' (b.fillIn θ)) K K (.row b.labels) .ty (.row (l :: b.labels)) r (fun t r' => .cons l t r') (fun t r' => r'.insert l t) (by rw [eb]; exact hr) hrl
      (fun _ _ _ ht hr' => ⟨hl, ht, hr'⟩) (fun _ _ _ h => List.mem_append.mp h) (fun _ _ _ => rfl) (fun _ r' θ θ₂ g he h => by dsimp only; rw [← Den.fill_low he hml₂]; exact h)
      fun n₃ U₃ S₃ t r' _ hS₃ ht hr' _ hrl' =>
    .pure (mkMod r' (b.fillIn S₃)) (mkMod_PW (by rw [Den.fillIn_labels]; exact hr'.mono_row fun _ h => List.mem_cons_of_mem _ h) (Den.sub_PW hS₃ hm₂ hml₂)) (mkMod_low hrl' (Den.sub_low hS₃ hml₂))
      fun θ g _ => by rw [mkMod_fill, Den.fill_after hS₃ θ hm₂ hml₂]

/-- The field `l`, small or not -/
def pickA (A : Algo) (l : String) (b : Den) (r : Ty) (o : Option Den) (ho : b.look l = o) (hb : b.PW U K) (hbl : b.Low n) (hr : PWF U K r (.row b.labels)) (hrl : ∀ i ∈ r.unks, i < n) :
    Ask n U (DenShape K) fun θ d => (∃ t, (r.fillIn θ).look l = some t ∧ d = .sm t) ∨ ∃ E, o.map (Den.fillIn θ) = some E ∧ Used K E d :=
  match o, ho with
  | some F, hF => (useA A F (look_PWD hb hF) (look_lowD hbl hF)).congr fun θ g hθ => by
      refine ⟨fun h => .inr ⟨_, rfl, h⟩, fun h => h.elim (fun ⟨t, e, _⟩ => ?_) fun ⟨E, e, h⟩ => by cases e; exact h⟩
      rw [look_of_WF (fillIn_WF hθ hr) (Den.mem_labels.mp (by rw [hF]; rfl))] at e; cases e
  | none, _ =>
    Ask.congr (P := fun θ d => ∃ t : Ty, t.WF K .ty ∧ (r.fillIn θ).look l = some (wrap false t) ∧ d = .sm t)
      (fun θ g hθ => ⟨fun ⟨t, _, e, h⟩ => .inl ⟨t, e, h⟩, fun h => h.elim (fun ⟨t, e, h⟩ => ⟨t, (WF_look (fillIn_WF hθ hr) e).2.1, e, h⟩) fun ⟨_, h, _⟩ => by cases h⟩) <|
    .look (P₂ := fun _ t d => d = .sm t) false l r hr hrl (fun _ _ _ _ _ h => h) fun n₃ U₃ S₃ t _ _ ht htl => .pure (.sm t) ht htl fun _ _ _ => Iff.rfl

def dotA (A : Algo) (e : ExpF) (l : String) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) : AskR n U (HasShape K) fun θ ns d => Typing.has (.dot e l) K (Γ.fillIn θ) ns d :=
  AskR.congr (Q := fun θ ns d => ns = [] ∧ ∃ ms m, Typing.has e K (Γ.fillIn θ) ms m ∧ m.WF K ∧ ∃ r : Ty, r.WF K (.row m.bigOf.labels) ∧ m.IsMod r m.bigOf ∧
      ((∃ t, r.look l = some t ∧ d = .sm t) ∨ ∃ E, m.bigOf.look l = some E ∧ Used K E d))
    (fun θ ns d _ => by
      constructor
      · rintro ⟨rfl, ms, m, h, hw, r, hr, hm, hd⟩; exact has_iff.mpr ⟨rfl, m, r, _, ms, h, hm, hw, hd⟩
      · intro h
        obtain ⟨rfl, m, r, big, ms, h, hm, hw, hd⟩ := has_iff.mp h
        cases IsMod.big hm
        exact ⟨rfl, ms, m, h, hw, r, ((Den.IsMod.wf hm).mp hw).1, hm, hd⟩) <|
  .plain <| moduleA A e Γ hΓ hΓl (fun _ m d => ∃ r : Ty, r.WF K (.row m.bigOf.labels) ∧ m.IsMod r m.bigOf ∧ ((∃ t, r.look l = some t ∧ d = .sm t) ∨ ∃ E, m.bigOf.look l = some E ∧ Used K E d)) fun n₁ U₁ S₁ m _ hS₁ hm hml =>
  Ask.congr (P := fun θ d => ∃ r : Ty, r.WF K (.row m.bigOf.labels) ∧ (m.fillIn θ).IsMod r (m.fillIn θ).bigOf ∧ ((∃ t, r.look l = some t ∧ d = .sm t) ∨ ∃ E, (m.fillIn θ).bigOf.look l = some E ∧ Used K E d))
    (fun θ g _ => by rw [bigOf_labels]) <|
  AskT.next (P₂ := fun θ r d => (∃ t, r.look l = some t ∧ d = .sm t) ∨ ∃ E, (m.fillIn θ).bigOf.look l = some E ∧ Used K E d) (modA m.bigOf.labels m hm hml)
    (fun r θ θ₂ g he h => by dsimp only; rw [← Den.fill_low he hml]; exact h) fun n₂ U₂ S₂ r _ hS₂ hr hrl =>
  have hm₂ := bigOf_PW (Den.sub_PW hS₂ hm hml); have hml₂ := bigOf_low (Den.sub_low hS₂ hml)
  let b := (m.fillIn S₂).bigOf
  have eb : b.labels = m.bigOf.labels := bigOf_labels S₂ m
  Ask.congr (P := fun θ d => (∃ t, (r.fillIn θ).look l = some t ∧ d = .sm t) ∨ ∃ E, (b.look l).map (Den.fillIn θ) = some E ∧ Used K E d)
    (fun θ g _ => by rw [← Den.fill_after hS₂ θ hm hml, bigOf_fill, look_fillD]) <|
  pickA A l b r _ rfl hm₂ hml₂ (by rw [eb]; exact hr) hrl

/-- A polymorphic field -/
def extPA (A : Algo) (e : ExpF) (l : String) (e' : ExpF) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) : AskR n U (HasShape K) fun θ ns d => Typing.has (.extP e l e') K (Γ.fillIn θ) ns d :=
  if hv : e'.isValue then
    let R : Den → Den → Ty → Den → Prop := fun Γ m r d => l ∉ m.bigOf.labels ∧ ∃ ms' a, Typing.has e' K Γ ms' a ∧ ms' = [] ∧ d = .mod r (.field l (.poly e' Γ a) m.bigOf)
    AskR.congr (Q := fun θ ns d => ns = [] ∧ ∃ ms m, Typing.has e K (Γ.fillIn θ) ms m ∧ m.WF K ∧ ∃ r : Ty, r.WF K (.row (l :: m.bigOf.labels)) ∧ m.IsMod r m.bigOf ∧ R (Γ.fillIn θ) m r d)
      (fun θ ns d _ => by
        constructor
        · rintro ⟨rfl, ms, m, h, hw, r, hr, hm, hl, _, a, h', rfl, rfl⟩
          exact has_iff.mpr ⟨rfl, hv, m, r, _, a, ms, h, hm, hw, hr, hl, h', .inr ⟨rfl, fun h => by cases h⟩⟩
        · intro h
          obtain ⟨rfl, _, m, r, big, a, ms, h, hm, hw, hr, hl, h', hd⟩ := has_iff.mp h
          cases IsMod.big hm
          exact ⟨rfl, ms, m, h, hw, r, hr, hm, hl, _, a, h', rfl, hd.elim (fun h => by cases h.2) (·.1)⟩) <|
    .plain <| moduleA A e Γ hΓ hΓl (fun Γ m d => ∃ r : Ty, r.WF K (.row (l :: m.bigOf.labels)) ∧ m.IsMod r m.bigOf ∧ R Γ m r d) fun n₁ U₁ S₁ m _ hS₁ hm hml =>
    have hΓ₁ := Den.sub_PW hS₁ hΓ hΓl; have hl₁ := Den.sub_low hS₁ hΓl
    Ask.congr (P := fun θ d => ∃ r : Ty, r.WF K (.row (l :: m.bigOf.labels)) ∧ (m.fillIn θ).IsMod r (m.fillIn θ).bigOf ∧ R ((Γ.fillIn S₁).fillIn θ) (m.fillIn θ) r d)
      (fun θ g _ => by rw [Den.fill_after hS₁ θ hΓ hΓl, bigOf_labels]) <|
    AskT.next (P₂ := fun θ r d => R ((Γ.fillIn S₁).fillIn θ) (m.fillIn θ) r d) (modA (l :: m.bigOf.labels) m hm hml)
      (fun r θ θ₂ g he h => by simp only [R] at h ⊢; rw [← Den.fill_low he hl₁, ← Den.fill_low he hml]; exact h) fun n₂ U₂ S₂ r _ hS₂ hr hrl =>
    if hl : l ∈ m.bigOf.labels then .no fun θ g _ h => h.1 (by rw [bigOf_labels]; exact hl) else
    have hΓ₂ := Den.sub_PW hS₂ hΓ₁ hl₁; have hl₂ := Den.sub_low hS₂ hl₁; have hm₂ := Den.sub_PW hS₂ hm hml; have hml₂ := Den.sub_low hS₂ hml
    Ask.congr (P := fun θ d => ∃ ms' a, Typing.has e' K (((Γ.fillIn S₁).fillIn S₂).fillIn θ) ms' a ∧ ms' = [] ∧
        d = .mod (r.fillIn θ) (.field l (.poly e' (((Γ.fillIn S₁).fillIn S₂).fillIn θ) a) ((m.fillIn S₂).fillIn θ).bigOf))
      (fun θ g _ => by simp only [R]; rw [Den.fill_after hS₂ θ hΓ₁ hl₁, Den.fill_after hS₂ θ hm hml, bigOf_labels]; simp [hl]) <|
    AskR.thenA (P₂ := fun θ ms' a d => ms' = [] ∧ d = .mod (r.fillIn θ) (.field l (.poly e' (((Γ.fillIn S₁).fillIn S₂).fillIn θ) a) ((m.fillIn S₂).fillIn θ).bigOf)) (A.has e' K _ hΓ₂ hl₂)
      (fun _ a θ θ₂ g he h => by dsimp only; rw [← fill_low hrl he, ← Den.fill_low he hml₂, ← Den.fill_low he hl₂]; exact h) fun ms' n₃ U₃ S₃ a _ hS₃ ha hal =>
    if hm' : ms' = [] then
      have ha : a.PW U₃ K := by subst hm'; have : a.PW U₃ (K ++ []) := ha; rwa [List.append_nil] at this
      have hm₃ := bigOf_PW (Den.sub_PW hS₃ hm₂ hml₂); have hml₃ := bigOf_low (Den.sub_low hS₃ hml₂)
      have eb : ((m.fillIn S₂).fillIn S₃).bigOf.labels = m.bigOf.labels := by rw [bigOf_labels, bigOf_labels]
      .pure (.mod (r.fillIn S₃) (.field l (.poly e' (((Γ.fillIn S₁).fillIn S₂).fillIn S₃) a) ((m.fillIn S₂).fillIn S₃).bigOf))
        ⟨by simp only [Den.labels]; rw [eb]; exact sub_PWF hS₃ hr hrl, by rw [eb]; exact hl, ⟨Den.sub_PW hS₃ hΓ₂ hl₂, ha⟩, hm₃⟩ ⟨sub_low hS₃ hrl, ⟨Den.sub_low hS₃ hl₂, hal⟩, hml₃⟩ fun θ g _ => by
          simp only [hm', true_and, Den.fillIn]
          rw [← bigOf_fill, Ans.fill_after (n' := n₃) (fun i hi => (hS₃ i hi).1) θ hr hrl, Den.fill_after hS₃ θ hm₂ hml₂, Den.fill_after hS₃ θ hΓ₂ hl₂]
    else .no fun _ _ _ h => hm' h.1
  else .no fun θ ns d _ h => hv (has_iff.mp h).2.1

/-- A module as a small type -/
def lowEA (A : Algo) (e : ExpF) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) : AskR n U (HasShape K) fun θ ns d => Typing.has (.low e) K (Γ.fillIn θ) ns d :=
  let R : Den → Den → Prop := fun m d => ∃ t, d = .sm t ∧ (m = .sm t ∨ ∃ r big r', m = .mod r big ∧ LowAt Typing K (fun _ => true) r big r' ∧ t = .rcd r')
  AskR.congr (Q := fun θ ns d => ns = [] ∧ ∃ ms m, Typing.has e K (Γ.fillIn θ) ms m ∧ m.WF K ∧ R m d)
    (fun θ ns d _ => ⟨fun ⟨h, ms, m, h₁, hw, t, h₂⟩ => has_iff.mpr ⟨h, m, ms, t, h₁, hw, h₂⟩, fun h => by obtain ⟨h, m, ms, t, h₁, hw, h₂⟩ := has_iff.mp h; exact ⟨h, ms, m, h₁, hw, t, h₂⟩⟩) <|
  .plain <| moduleA A e Γ hΓ hΓl (fun _ m d => R m d) fun n₁ U₁ S₁ m _ _ hm hml =>
  match m, hm, hml with
  | .sm t, hm, hml => .pure (.sm t) hm hml fun θ g _ => ⟨fun ⟨t', e, h⟩ => h.elim (fun h => e.trans h.symm) fun ⟨_, _, _, h, _⟩ => (by cases h), fun e => ⟨_, e, .inl rfl⟩⟩
  | .mod r b, hm, hml =>
    Ask.congr (P := fun θ d => ∃ r' : Ty, r'.WF K (.row []) ∧ LowAt Typing K (fun _ => true) (r.fillIn θ) (b.fillIn θ) r' ∧ d = .sm (.rcd r'))
      (fun θ d hθ => ⟨fun ⟨r', _, h, e⟩ => ⟨_, e, .inr ⟨_, _, r', rfl, h, rfl⟩⟩, fun ⟨t, e, h⟩ => h.elim (fun h => by cases h) fun ⟨_, _, r', h₁, h₂, h₃⟩ => by
        cases h₁; subst h₃; have := Den.fill_WF hθ hm; exact ⟨r', low_WF' this.2 this.1 h₂, h₂, e⟩⟩) <|
    AskT.next (P₂ := fun _ r' d => d = .sm (.rcd r')) (lowA A (fun _ => true) b r [] hm.2 hml.2 (by rw [List.append_nil]; exact hm.1) hml.1 (by simp)) (fun _ _ _ _ _ h => h) fun n₂ U₂ S₂ r' _ _ hr hrl =>
    .pure (.sm (.rcd r')) hr hrl fun _ _ _ => Iff.rfl
  | .tc _ _, _, _ | .fct _ _ _, _, _ | .poly _ _ _, _, _ | .nil, _, _ | .tail _, _, _ | .bind _ _, _, _ | .field _ _ _, _, _ => .no fun θ d _ ⟨_, _, h⟩ => h.elim (fun h => by cases h) fun ⟨_, _, _, h, _⟩ => by cases h

/-- Some value of a type `'a₁ … 'aₙ => w` -/
def anyVA (j : Nat) (w : WTy) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) : AskR n U (HasShape K) fun θ ns d => Typing.has (.anyV j w) K (Γ.fillIn θ) ns d :=
  AskR.congr (Q := fun θ ns d => ns = [] ∧ ∃ L, WFs K L (List.replicate j .ty) ∧ True ∧ ∃ t : Ty, t.WF K .ty ∧ w.Is K (envOf (Γ.fillIn θ)) (ownL L) t ∧ d = .sm t)
    (fun θ ns d _ => by
      constructor
      · rintro ⟨h, L, hL, _, t, ht, h₁, e⟩
        refine has_iff.mpr ⟨h, ownL L, t, fun i hi => hL.get (by simp [hi]), fun i hi => ?_, e, h₁, ht⟩
        have := hL.length; simp at this
        unfold ownL; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      · intro h
        obtain ⟨h, us, t, h₁, h₂, e, h₃, ht⟩ := has_iff.mp h
        have eo : ownL ((List.range j).map us) = us := funext fun i => by
          unfold ownL
          by_cases hi : i < j
          · simp [List.getD_eq_getElem?_getD, hi]
          · simp [List.getD_eq_getElem?_getD, hi, h₂ i (Nat.le_of_not_lt hi)]
        refine ⟨h, (List.range j).map us, .of_get (by simp) fun i κ hκ => ?_, trivial, t, ht, by rw [eo]; exact h₃, e⟩
        have hi := (List.getElem?_eq_some_iff.mp hκ).1; simp at hi
        obtain rfl := List.eq_of_mem_replicate (List.mem_of_getElem? hκ)
        show (ownL _ i).WF K _; rw [eo]; exact h₁ i hi) <|
  .plain <| .list (P₂ := fun θ L d => ∃ t : Ty, t.WF K .ty ∧ w.Is K (envOf (Γ.fillIn θ)) (ownL L) t ∧ d = .sm t) (freshL K j)
    (fun L θ θ₂ g he h => by dsimp only; rw [← Den.fill_low he hΓl]; exact h) fun n₁ U₁ S₁ L _ hS₁ hL =>
  have hL : Pats n₁ U₁ K L (List.replicate j .ty) := hL
  Ask.congr (P := fun θ d => ∃ t : Ty, t.WF K .ty ∧ Means K (Γ.fillIn S₁) (ownL L) w θ t ∧ d = .sm t)
    (fun θ d _ => by unfold Means; rw [← ownL_map, Den.fill_after hS₁ θ hΓ hΓl]) <|
  AskT.next (P₂ := fun _ t d => d = .sm t) (resolve (List.prefix_refl K) w .ty _ _ (Den.sub_PW hS₁ hΓ hΓl) (Den.sub_low hS₁ hΓl) hL.own) (fun _ _ _ _ _ h => h) fun n₂ U₂ S₂ t _ _ ht htl =>
  .pure (.sm t) ht htl fun _ _ _ => Iff.rfl

def typA (w : WTy) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) : AskR n U (HasShape K) fun θ ns d => Typing.has (.typ w) K (Γ.fillIn θ) ns d :=
  AskR.congr (Q := fun θ ns d => ns = [] ∧ ∃ a : Ty, a.WF K .ty ∧ Means K Γ (fun _ => .nil) w θ a ∧ d = .sm (.typ a))
    (fun θ ns d _ => ⟨fun ⟨h, a, ha, hm, e⟩ => has_iff.mpr ⟨h, a, e, hm, ha⟩, fun h => by obtain ⟨h, a, e, hm, ha⟩ := has_iff.mp h; exact ⟨h, a, ha, hm, e⟩⟩) <|
  .plain <| AskT.next (P₂ := fun _ a d => d = .sm (.typ a)) (resolve (List.prefix_refl K) w .ty Γ _ hΓ hΓl .none) (fun _ _ _ _ _ h => h) fun n₁ U₁ S₁ a _ _ ha hal =>
  .pure (.sm (.typ a)) ha hal fun _ _ _ => Iff.rfl

def anyA (s : SigF) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) : AskR n U (HasShape K) fun θ ns d => Typing.has (.any s) K (Γ.fillIn θ) ns d :=
  if hs : s.WF then
    if hsc : s.Scoped then
      AskR.congr (Q := fun θ ns d => ns = s.kinds ∧ SelfF s K (Γ.fillIn θ) d) (fun θ ns d _ => ⟨fun ⟨h, h'⟩ => has_iff.mpr ⟨h, hs, h'⟩, fun h => by obtain ⟨h, _, h'⟩ := has_iff.mp h; exact ⟨h, h'⟩⟩) <|
      .const s.kinds (selfA s hs hsc Γ hΓ hΓl)
    else none
  else .no fun θ ns d _ h => hs (has_iff.mp h).2.1

def sealA (A : Algo) (e : ExpF) (s : SigF) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) : AskR n U (HasShape K) fun θ ns d => Typing.has (.seal e s) K (Γ.fillIn θ) ns d :=
  if hs : s.WF then
    if hsc : s.Scoped then
      AskR.congr (Q := fun θ ns d => ns = s.kinds ∧ ∃ ms a, Typing.has e K (Γ.fillIn θ) ms a ∧ a.WF K ∧ s.Ok a.bigOf ∧ ∃ L, WFs K L s.kinds ∧ Typing.mat s K (Γ.fillIn θ) a (ownL L) ∧ SelfF s K (Γ.fillIn θ) d)
        (fun θ ns d _ => by
          constructor
          · rintro ⟨h, ms, a, h₁, ha, hk, L, _, h₂, h₃⟩; exact has_iff.mpr ⟨h, hs, a, _, ms, h₁, ha, hk, h₂, h₃⟩
          · intro h
            obtain ⟨h, _, a, own, ms, h₁, ha, hk, h₂, h₃⟩ := has_iff.mp h
            obtain ⟨L, hL, e⟩ := mat_list ha h₂; subst e
            exact ⟨h, ms, a, h₁, ha, hk, L, hL, h₂, h₃⟩) <|
      .const s.kinds <| moduleA A e Γ hΓ hΓl (fun Γ a d => s.Ok a.bigOf ∧ ∃ L, WFs K L s.kinds ∧ Typing.mat s K Γ a (ownL L) ∧ SelfF s K Γ d) fun n₁ U₁ S₁ a _ hS₁ ha hal =>
      have hΓ₁ := Den.sub_PW hS₁ hΓ hΓl; have hl₁ := Den.sub_low hS₁ hΓl
      if hk : s.Ok a.bigOf then
      Ask.congr (P := fun θ d => ∃ L, WFs K L s.kinds ∧ Typing.mat s K ((Γ.fillIn S₁).fillIn θ) (a.fillIn θ) (ownL L) ∧ SelfF s K ((Γ.fillIn S₁).fillIn θ) d)
        (fun θ g _ => by rw [Den.fill_after hS₁ θ hΓ hΓl]; exact ⟨fun h => ⟨(ok_fillIn θ).mpr hk, h⟩, (·.2)⟩) <|
      .list (P₂ := fun θ _ d => SelfF s K ((Γ.fillIn S₁).fillIn θ) d) (A.mat s hs K _ a hΓ₁ hl₁ ha hal) (fun _ θ θ₂ g he h => by dsimp only; rw [← Den.fill_low he hl₁]; exact h)
        fun n₂ U₂ S₂ L _ hS₂ _ =>
      (selfA s hs hsc _ (Den.sub_PW hS₂ hΓ₁ hl₁) (Den.sub_low hS₂ hl₁)).congr fun θ g _ => by rw [Den.fill_after hS₂ θ hΓ₁ hl₁]; exact Iff.rfl
      else .no fun θ g _ h => hk ((ok_fillIn θ).mp h.1)
    else none
  else .no fun θ ns d _ h => hs (has_iff.mp h).2.1

def fnA (A : Algo) (s : SigF) (e : ExpF) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) : AskR n U (HasShape K) fun θ ns d => Typing.has (.fn s e) K (Γ.fillIn θ) ns d :=
  if hs : s.WF then
    if hsc : s.Scoped then
      AskR.congr (Q := fun θ ns d => ns = [] ∧ ∃ p, SelfF s K (Γ.fillIn θ) p ∧ ∃ ms b, Typing.has e (K ++ s.kinds) (.bind p (Γ.fillIn θ)) ms b ∧ d = .fct s e (Γ.fillIn θ))
        (fun θ ns d _ => by
          constructor
          · rintro ⟨h, p, hp, ms, b, hb, e⟩; exact has_iff.mpr ⟨h, e, hs, p, ms, b, hp, hb⟩
          · intro h; obtain ⟨h, e, _, p, ms, b, hp, hb⟩ := has_iff.mp h; exact ⟨h, p, hp, ms, b, hb, e⟩) <|
      .plain <| Option.bind (selfA s hs hsc Γ hΓ hΓl) fun sa =>
      Ask.after (P₂ := fun θ p d => ∃ ms b, Typing.has e (K ++ s.kinds) (.bind p (Γ.fillIn θ)) ms b ∧ d = .fct s e (Γ.fillIn θ)) (fun p θ θ₂ g he h => by dsimp only; rw [← Den.fill_low he hΓl]; exact h) sa
        fun n₁ U₁ S₁ p _ hS₁ hp hpl =>
      have hΓ₁ := Den.sub_PW hS₁ hΓ hΓl; have hl₁ := Den.sub_low hS₁ hΓl
      Ask.congr (P := fun θ d => ∃ ms b, Typing.has e (K ++ s.kinds) ((Den.bind p (Γ.fillIn S₁)).fillIn θ) ms b ∧ d = .fct s e ((Γ.fillIn S₁).fillIn θ))
        (fun θ g _ => by rw [Den.fillIn, Den.fill_after hS₁ θ hΓ hΓl]) <|
      AskR.thenA (P₂ := fun θ _ _ d => d = .fct s e ((Γ.fillIn S₁).fillIn θ)) (A.has e (K ++ s.kinds) (.bind p (Γ.fillIn S₁)) ⟨hp, hΓ₁.of_prefix (List.prefix_append _ _)⟩ ⟨hpl, hl₁⟩)
        (fun _ _ θ θ₂ g he h => by dsimp only; rw [← Den.fill_low he hl₁]; exact h) fun ms n₂ U₂ S₂ b _ hS₂ _ _ =>
      .pure (.fct s e ((Γ.fillIn S₁).fillIn S₂)) ⟨hs, Den.sub_PW hS₂ hΓ₁ hl₁⟩ (show Den.Low n₂ _ from Den.sub_low hS₂ hl₁) fun θ g _ => by rw [Den.fillIn, Den.fill_after hS₂ θ hΓ₁ hl₁]
    else none
  else .no fun θ ns d _ h => hs (has_iff.mp h).2.2.1

def letA (A : Algo) (e e' : ExpF) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) : AskR n U (HasShape K) fun θ ns d => Typing.has (.let_ e e') K (Γ.fillIn θ) ns d :=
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
      (A.has e' K (.bind (.poly e (Γ.fillIn S₁) a) (Γ.fillIn S₁)) ⟨⟨hΓ₁, ha'⟩, hΓ₁⟩ ⟨⟨hl₁, hal⟩, hl₁⟩).congr fun θ ns g _ => by
        simp only [Den.fillIn]; rw [Den.fill_after hS₁ θ hΓ hΓl]; simp [hm]
    else .no fun _ _ _ _ h => hm h.1
  else
    AskR.congr (Q := fun θ ns d => ∃ ms a, Typing.has e K (Γ.fillIn θ) ms a ∧ ∃ ns', ns = ms ++ ns' ∧ Typing.has e' (K ++ ms) (.bind a (Γ.fillIn θ)) ns' d)
      (fun θ ns d _ => by
        rw [has_iff]; simp only [Step, hv]
        exact ⟨fun ⟨ms, a, h, ns', e, h'⟩ => ⟨ms, a, ns', e, h, h'⟩, fun ⟨ms, a, ns', e, h, h'⟩ => ⟨ms, a, h, ns', e, h'⟩⟩) <|
    .andThen (P₂ := fun θ ms a ns d => ∃ ns', ns = ms ++ ns' ∧ Typing.has e' (K ++ ms) (.bind a (Γ.fillIn θ)) ns' d) (A.has e K Γ hΓ hΓl)
      (fun _ a θ θ₂ ns g he h => by dsimp only; rw [← Den.fill_low he hΓl]; exact h) fun ms n₁ U₁ S₁ a _ hS₁ ha hal =>
    (AskR.prepend ms (A.has e' (K ++ ms) (.bind a (Γ.fillIn S₁)) ⟨ha, (Den.sub_PW hS₁ hΓ hΓl).of_prefix (List.prefix_append _ _)⟩ ⟨hal, Den.sub_low hS₁ hΓl⟩)).congr fun θ ns g _ => by
      simp only [Den.fillIn]; rw [Den.fill_after hS₁ θ hΓ hΓl]

end

theorem int_iff {K : List Kind} (Γ : Den) (ns : List Kind) (d : Den) : (ns = [] ∧ d = .sm (.int)) ↔ Typing.has .int K Γ ns d := (@has_iff .int K Γ ns d).symm
theorem bool_iff {K : List Kind} (Γ : Den) (ns : List Kind) (d : Den) : (ns = [] ∧ d = .sm (.bool)) ↔ Typing.has .bool K Γ ns d := (@has_iff .bool K Γ ns d).symm
theorem emp_iff {K : List Kind} (Γ : Den) (ns : List Kind) (d : Den) : (ns = [] ∧ d = .sm (.rcd .nil)) ↔ Typing.has .emp K Γ ns d := (@has_iff .emp K Γ ns d).symm

/-- An expression with one type -/
def constA {n : Nat} {U : Unks} {K : List Kind} (e : ExpF) (t : Ty) (Γ : Den) (ht : PWF U K t .ty) (hl : t.unks = []) (hf : ∀ θ, t.fillIn θ = t) (h : ∀ Γ ns d, (ns = [] ∧ d = .sm t) ↔ Typing.has e K Γ ns d) :
    AskR n U (HasShape K) fun θ ns d => Typing.has e K (Γ.fillIn θ) ns d :=
  .congr (Q := fun _ ns d => ns = [] ∧ d = .sm t) (fun _ _ _ _ => h _ _ _) <|
  .plain <| .pure (.sm t) ht (fun i hi => by rw [hl] at hi; cases hi) fun θ g _ => by rw [Den.fillIn, hf]

/-! ## The algorithm -/

def tconA (m : Nat) (w : WTy) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) : AskR n U (HasShape K) fun θ ns d => Typing.has (.tcon m w) K (Γ.fillIn θ) ns d :=
  AskR.congr (Q := fun θ ns d => ns = [] ∧ ∃ a : Ty, a.WF K .ty (some m) ∧ Means K Γ (fun _ => .nil) w θ a K (some m) ∧ d = .tc m a)
    (fun θ ns d _ => ⟨fun ⟨h, a, ha, hm, e⟩ => has_iff.mpr ⟨h, a, e, hm, ha⟩, fun h => by obtain ⟨h, a, e, hm, ha⟩ := has_iff.mp h; exact ⟨h, a, ha, hm, e⟩⟩) <|
  .plain <| AskT.next (P₂ := fun _ a d => d = .tc m a) (resolveO (List.prefix_refl K) w .ty Γ _ hΓ hΓl .none) (fun _ _ _ _ _ h => h) fun n₁ U₁ S₁ a _ _ ha hal =>
  .pure (.tc m a) ha hal fun _ _ _ => Iff.rfl

def Algo.next (A : Algo) : Algo where
  has e K _ _ Γ hΓ hΓl :=
    match e with
    | .var x => varA A x Γ hΓ hΓl
    | .int => constA .int (.int) Γ trivial rfl (fun _ => rfl) int_iff
    | .bool => constA .bool (.bool) Γ trivial rfl (fun _ => rfl) bool_iff
    | .emp => constA .emp (.rcd .nil) Γ trivial rfl (fun _ => rfl) emp_iff
    | .lam e => lamA A e Γ hΓ hΓl
    | .app f e => appA A f e Γ hΓ hΓl
    | .ext e l e' => extA A e l e' Γ hΓ hΓl
    | .drop e l => dropA A e l Γ hΓ hΓl
    | .dot e l => dotA A e l Γ hΓ hΓl
    | .typ w => typA w Γ hΓ hΓl
    | .tcon m w => tconA m w Γ hΓ hΓl
    | .extP e l e' => extPA A e l e' Γ hΓ hΓl
    | .low e => lowEA A e Γ hΓ hΓl
    | .anyV j w => anyVA j w Γ hΓ hΓl
    | .seal e s => sealA A e s Γ hΓ hΓl
    | .let_ e e' => letA A e e' Γ hΓ hΓl
    | .fn s e => fnA A s e Γ hΓ hΓl
    | .any s => anyA s Γ hΓ hΓl
    | .ref e => refA A e Γ hΓ hΓl
  mat s hs _ _ _ Γ a hΓ hΓl ha hal := matStep A s hs Γ a hΓ hΓl ha hal

def algo : Nat → Algo
  | 0 => .none
  | f + 1 => (algo f).next

/-! ## Whole programs -/

/-- The answer of an algorithm for a program. `none`: gave up. `some none`: no type. `some (some σ)`: the types are the instances of `σ`. -/
def Algo.infer (A : Algo) (e : ExpF) : Option (Option SchemeF) :=
  (A.has e [] (n := 0) (U := fun _ => ([], .ty)) .nil trivial trivial).map fun r =>
    match r.ans with
    | .ok n U _ d _ => some ⟨r.ns, (List.range n).map fun i => if i ∈ d.unks then ((U i).1.length, (U i).2) else (0, .ty), d⟩
    | .no _ => Option.none

theorem Algo.infer_none {A : Algo} {e : ExpF} (h : A.infer e = some Option.none) (ns : List Kind) (d : Den) : ¬ HasDen e [] .nil ns d := by
  intro hd
  obtain ⟨⟨ns₀, a, u⟩, _, h⟩ := Option.map_eq_some_iff.mp h
  cases a with
  | ok n U S d a => cases h
  | no a =>
    have h₀ : Sol (fun _ => ([], .ty)) fun _ => .int := fun _ => trivial
    cases u _ ns d h₀ hd
    exact a _ d h₀ hd

/-- **Inference is right and complete whenever it answers.** -/
theorem Algo.infer_some {A : Algo} {e : ExpF} {σ : SchemeF} (h : A.infer e = some (some σ)) (ns : List Kind) (d : Den) : HasDen e [] .nil ns d ↔ σ.Inst ns d := by
  obtain ⟨⟨ns₀, a, u⟩, _, h⟩ := Option.map_eq_some_iff.mp h
  have h₀ : Sol (fun _ => ([], .ty)) fun _ => .int := fun _ => trivial
  cases a with
  | no a => cases h
  | ok n U S d₀ a =>
    cases h
    have hget : ∀ i, i < n → ((List.range n).map fun i => if i ∈ d₀.unks then ((U i).1.length, (U i).2) else (0, .ty))[i]? = some (if i ∈ d₀.unks then ((U i).1.length, (U i).2) else (0, .ty)) :=
      fun i hi => by simp [hi]
    have hpre : ∀ i ∈ d₀.unks, (U i).1 <+: ns₀ := fun i hi => Den.unk_info (K := ns₀) a.out hi
    constructor
    · intro hd
      cases u _ ns d h₀ hd
      obtain ⟨θ, h₁, _, h₃⟩ := a.complete _ d h₀ hd
      refine ⟨rfl, fun i => if i ∈ d₀.unks then θ i else .int, fun i m k hi => ?_, by rw [h₃]; exact Den.fill_congr fun i hi => by simp [hi]⟩
      have hn : i < n := by have := (List.getElem?_eq_some_iff.mp hi).1; simpa using this
      rw [hget i hn] at hi
      by_cases h : i ∈ d₀.unks
      · simp only [h, ite_true, Option.some.injEq, Prod.mk.injEq] at hi ⊢
        obtain ⟨rfl, rfl⟩ := hi
        exact ⟨WF_prefix (hpre i h) (h₁ i), below_of_WF (h₁ i)⟩
      · simp only [h, ite_false, Option.some.injEq, Prod.mk.injEq] at hi ⊢
        obtain ⟨rfl, rfl⟩ := hi
        exact ⟨trivial, trivial⟩
    · rintro ⟨rfl, s, hs, rfl⟩
      let θ : Nat → Ty := fun i => if i ∈ d₀.unks then s i else (U i).2.some
      have hθ : Sol U θ := fun i => by
        by_cases h : i ∈ d₀.unks
        · simp only [θ, h, ite_true]
          have := hs i (U i).1.length (U i).2 (by rw [← if_pos (c := i ∈ d₀.unks) (t := ((U i).1.length, (U i).2)) (e := (0, .ty)) h]; exact hget i (Den.low_iff.mp a.low i h))
          obtain ⟨ms, e⟩ := hpre i h
          rw [← e] at this; exact this.1.strengthen this.2
        · simp only [θ, h, ite_false]; exact some_WF _ _
      have := a.sound _ θ h₀ hθ fun i hi => absurd hi (Nat.not_lt_zero i)
      rwa [show d₀.fillIn s = d₀.fillIn θ from Den.fill_congr fun i hi => by simp [θ, hi]]

def infer (f : Nat) (e : ExpF) : Option (Option SchemeF) := (algo f).infer e

theorem infer_none {f : Nat} {e : ExpF} (h : infer f e = some none) (ns : List Kind) (d : Den) : ¬ HasDen e [] .nil ns d := Algo.infer_none h ns d

theorem infer_some {f : Nat} {e : ExpF} {σ : SchemeF} (h : infer f e = some (some σ)) (ns : List Kind) (d : Den) : HasDen e [] .nil ns d ↔ σ.Inst ns d := Algo.infer_some h ns d

/-- Two answers, after any numbers of rounds, say the same. -/
theorem infer_agree {f f' : Nat} {e : ExpF} {σ σ' : SchemeF} (h : infer f e = some (some σ)) (h' : infer f' e = some (some σ')) (ns : List Kind) (d : Den) : σ.Inst ns d ↔ σ'.Inst ns d := by
  rw [← infer_some h, ← infer_some h']

end OneML.Principal
