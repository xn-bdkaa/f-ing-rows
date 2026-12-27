import OneML.InferMatch

/-!
# The parameter of a functor (for `OneML/Infer.lean`)

`selfA`: what a parameter with a given signature stands for.
-/

namespace OneML.Principal

open Ty

/-! ## The type of a module with a signature, as a written type -/

def WTy.withTail (e : WTy) : WTy → WTy
  | .cons l a r => .cons l a (withTail e r)
  | _ => e

theorem Row_iff {K : List Kind} {Γ : Env} {own : Nat → Ty} {tail : Ty} {e : WTy} (he : ∀ t, e.Is K Γ own t ↔ t = tail) : ∀ {w : WTy} {t : Ty}, w.Row K Γ own tail t ↔ (WTy.withTail e w).Is K Γ own t
  | .cons _ _ _, _ => by simp only [WTy.Row, WTy.withTail, WTy.Is, Row_iff he]
  | .int, t | .bool, t | .own _, t | .path _ _, t | .arr _ _, t | .typ _, t | .rcd _, t | .nil, t => (he t).symm

def headsW (w : WTy) : List String → Nat → WTy
  | [], _ => w
  | l :: ts, i => .cons l (.typ (.own i)) (headsW w ts (i + 1))

theorem headsW_iff {K : List Kind} {Γ : Env} {own : Nat → Ty} {w : WTy} : ∀ (ts : List String) (i : Nat) {t : Ty},
    (headsW w ts i).Is K Γ own t ↔ ∃ r, w.Is K Γ own r ∧ t = Sig.typeFields own ts i r
  | [], _, t => ⟨fun h => ⟨t, h, rfl⟩, fun ⟨_, h, e⟩ => by rw [e]; exact h⟩
  | l :: ts, i, t => by
    constructor
    · rintro ⟨t₁, t₂, e, ⟨_, e₁, e₂⟩, h⟩
      obtain ⟨r, hr, e'⟩ := (headsW_iff ts (i + 1)).mp h
      cases (show _ = _ from e₂)
      exact ⟨r, hr, by rw [e, e₁, e']; rfl⟩
    · rintro ⟨r, hr, e⟩
      exact ⟨_, _, e, ⟨_, rfl, rfl⟩, (headsW_iff ts (i + 1)).mpr ⟨r, hr, rfl⟩⟩

namespace Sig

def tailW (s : Sig) : WTy := if s.rest.isSome then .own s.types.length else .nil

/-- The fields of a module with the signature -/
def selfW (s : Sig) : WTy := headsW (WTy.withTail s.tailW s.fields) s.types 0

theorem Self_iff {s : Sig} {K : List Kind} {Γ : Env} {own : Nat → Ty} {r : Ty} : s.Self K Γ own (.rcd r) ↔ s.selfW.Is K Γ own r := by
  unfold Self selfW
  rw [headsW_iff]
  refine exists_congr fun r₀ => and_congr (Row_iff fun t => ?_) ⟨fun h => Ty.rcd.inj h, fun h => by rw [h]⟩
  unfold tailW; split <;> exact Iff.rfl

theorem owns_withTail {e : WTy} {i : Nat} : ∀ {w : WTy}, i ∈ (WTy.withTail e w).owns → i ∈ e.owns ∨ i ∈ w.owns
  | .cons _ a r, h => by
    rcases List.mem_append.mp h with h | h
    · exact .inr (List.mem_append_left _ h)
    · exact (owns_withTail h).imp id (List.mem_append_right _)
  | .int, h | .bool, h | .own _, h | .path _ _, h | .arr _ _, h | .typ _, h | .rcd _, h | .nil, h => .inl h

theorem owns_heads {w : WTy} {i : Nat} : ∀ {ts : List String} {j : Nat}, i ∈ (headsW w ts j).owns → i < j + ts.length ∨ i ∈ w.owns
  | [], _, h => .inr h
  | l :: ts, j, h => by
    rcases List.mem_append.mp h with h | h
    · rw [List.mem_singleton.mp h]; left; simp
    · refine (owns_heads h).imp (fun h => ?_) id; simp only [List.length_cons]; omega

theorem selfW_owns {s : Sig} (hs : s.Scoped) : ∀ i ∈ s.selfW.owns, i < s.kinds.length := fun i hi => by
  rcases owns_heads hi with h | h
  · have : s.types.length ≤ s.kinds.length := by unfold Sig.kinds; simp
    omega
  · rcases owns_withTail h with h | h
    · unfold tailW at h
      cases e : s.rest with
      | none => rw [e] at h; simp [WTy.owns] at h
      | some ls => rw [e] at h; simp [WTy.owns] at h; rw [kinds_some e, h]; simp
    · exact hs i h

end Sig

/-! ## The functor fields -/

namespace SigF

/-- Parameters of functor fields are well-formed. -/
def ArgsWF : SigF → Prop
  | .base _ => True
  | .func _ a _ s => a.WF ∧ s.ArgsWF

instance : (s : SigF) → Decidable s.WF := fun s =>
  match h : s.sig.rest with
  | none => decidable_of_iff (s.sig.WF ∧ s.funLabels.Nodup ∧ (∀ l ∈ s.funLabels, l ∉ s.sig.labels)) (by unfold WF; rw [h]; simp)
  | some ls => decidable_of_iff (s.sig.WF ∧ s.funLabels.Nodup ∧ (∀ l ∈ s.funLabels, l ∉ s.sig.labels) ∧ ∀ l ∈ s.funLabels, l ∈ ls) (by unfold WF; rw [h]; simp)

def decArgs : (s : SigF) → Decidable s.ArgsWF
  | .base _ => .isTrue trivial
  | .func _ a _ s => @instDecidableAnd _ _ (inferInstanceAs (Decidable a.WF)) (decArgs s)

instance (s : SigF) : Decidable s.ArgsWF := decArgs s

theorem funs_labels (Γ : Den) : ∀ s : SigF, (s.funs Γ).labels = s.funLabels
  | .base _ => rfl
  | .func _ _ _ s => by simp [funs, Den.labels, funLabels, funs_labels Γ s]

theorem funs_fill (θ : Nat → Ty) (Γ : Den) : ∀ s : SigF, (s.funs Γ).fillIn θ = s.funs (Γ.fillIn θ)
  | .base _ => rfl
  | .func _ _ _ s => by simp [funs, Den.fillIn, funs_fill θ Γ s]

theorem funs_PW {U : Unks} {K : List Kind} {Γ : Den} (hΓ : Γ.PW U K) : ∀ {s : SigF}, s.ArgsWF → s.funLabels.Nodup → (s.funs Γ).PW U K
  | .base _, _, _ => trivial
  | .func _ _ _ s, h, hn => ⟨by rw [funs_labels]; exact (List.nodup_cons.mp hn).1, ⟨h.1, hΓ⟩, funs_PW hΓ h.2 (List.nodup_cons.mp hn).2⟩

theorem funs_low {n : Nat} {Γ : Den} (hΓ : Γ.Low n) : ∀ {s : SigF}, (s.funs Γ).Low n
  | .base _ => trivial
  | .func _ _ _ _ => ⟨hΓ, funs_low hΓ⟩

theorem args_of_WF {K : List Kind} {Γ : Den} : ∀ {s : SigF}, (s.funs Γ).WF K → s.ArgsWF
  | .base _, _ => trivial
  | .func _ _ _ _, h => ⟨h.2.1.1, args_of_WF h.2.2⟩

/-- Every abstract type that is mentioned is there (functor fields are looked at when they are used). -/
def Scoped (s : SigF) : Prop := s.sig.Scoped

instance (s : SigF) : Decidable s.Scoped := inferInstanceAs (Decidable s.sig.Scoped)

end SigF

/-! ## The module of the abstract types -/

theorem insert_fill {U : Unks} {K : List Kind} {θ : Nat → Ty} {l : String} {a r : Ty} {ls : List String} {o : Bool} (h : l ∉ ls) (ha : PWF U K a .ty o) (hr : PWF U K r (.row (l :: ls)) o) :
    (r.insert l a).fillIn θ = (r.fillIn θ).insert l (a.fillIn θ) := by
  have h₀ := look_of_PWF hr List.mem_cons_self
  rw [fill_split (PWF_insert h ha hr) (look_insert h₀), without_insert h₀]

section
variable {n : Nat} {U : Unks} {K : List Kind}

theorem typeFields_pat {own : Nat → Ty} (θ : Nat → Ty) : ∀ (ts : List String) (j : Nat) (ls : List String), ts.Nodup → (∀ l ∈ ts, l ∉ ls) →
    (∀ i, i < ts.length → PWF U K (own (j + i)) .ty) →
      PWF U K (Sig.typeFields own ts j .nil) (.row ls) ∧ (Sig.typeFields own ts j .nil).fillIn θ = Sig.typeFields (fun i => (own i).fillIn θ) ts j .nil
  | [], _, _, _, _, _ => ⟨trivial, rfl⟩
  | l :: ts, j, ls, hn, hl, ho => by
    have hn' := List.nodup_cons.mp hn
    have ih := typeFields_pat θ ts (j + 1) (l :: ls) hn'.2 (fun m hm h => (List.mem_cons.mp h).elim (fun e => hn'.1 (e ▸ hm)) (hl m (List.mem_cons_of_mem _ hm)))
      fun i hi => by rw [show j + 1 + i = j + (i + 1) by omega]; exact ho (i + 1) (by simpa using hi)
    have h₀ := ho 0 (by simp)
    have hl₀ := hl l List.mem_cons_self
    refine ⟨PWF_insert hl₀ (show PWF U K (.typ _) .ty from h₀) ih.1, ?_⟩
    simp only [Sig.typeFields]
    rw [insert_fill hl₀ (show PWF U K (.typ (own j)) .ty from h₀) ih.1, ih.2]; rfl

theorem typeFields_low {own : Nat → Ty} : ∀ (ts : List String) (j : Nat), (∀ i, i < ts.length → ∀ k ∈ (own (j + i)).unks, k < n) → ∀ k ∈ (Sig.typeFields own ts j .nil).unks, k < n
  | [], _, _, _, h => by simp [Sig.typeFields, Ty.unks] at h
  | l :: ts, j, ho, k, h => by
    rcases unks_insert.mp h with h | h
    · exact ho 0 (by simp) k h
    · exact typeFields_low ts (j + 1) (fun i hi => by rw [show j + 1 + i = j + (i + 1) by omega]; exact ho (i + 1) (by simpa using hi)) k h

theorem types_own {s : Sig} {own : Nat → Ty} (ho : OwnOK n U K s.kinds own) {j : Nat} (hj : j < s.types.length) : PWF U K (own j) .ty ∧ ∀ k ∈ (own j).unks, k < n := by
  rcases ho j with ⟨κ, h, h'⟩ | ⟨h, _⟩
  · rw [kinds_types hj] at h; cases h; exact h'
  · rw [kinds_types hj] at h; cases h

theorem typesOf_PW {s : Sig} (hs : s.WF) {own : Nat → Ty} (ho : OwnOK n U K s.kinds own) : (typesOf s own).PW U K ∧ (typesOf s own).Low n :=
  ⟨(typeFields_pat .unk s.types 0 [] (types_nodup hs) (by simp) fun i hi => by rw [Nat.zero_add]; exact (types_own ho hi).1).1,
    typeFields_low s.types 0 fun i hi => by rw [Nat.zero_add]; exact (types_own ho hi).2⟩

theorem typesOf_fill {s : Sig} (hs : s.WF) {own : Nat → Ty} (ho : OwnOK n U K s.kinds own) (θ : Nat → Ty) : (typesOf s own).fillIn θ = typesOf s fun i => (own i).fillIn θ := by
  unfold typesOf; simp only [Den.fillIn, Ty.fillIn]
  rw [(typeFields_pat θ s.types 0 [] (types_nodup hs) (by simp) fun i hi => by rw [Nat.zero_add]; exact (types_own ho hi).1).2]

theorem typeFields_congr {own own' : Nat → Ty} {r : Ty} : ∀ (ts : List String) (j : Nat), (∀ i, i < ts.length → own (j + i) = own' (j + i)) → Sig.typeFields own ts j r = Sig.typeFields own' ts j r
  | [], _, _ => rfl
  | l :: ts, j, h => by
    simp only [Sig.typeFields]
    have e := typeFields_congr (own := own) (own' := own') (r := r) ts (j + 1) fun i hi => by rw [show j + 1 + i = j + (i + 1) by omega]; exact h (i + 1) (by simpa using hi)
    rw [e, show own j = own' j from h 0 (by simp)]

theorem typesOf_congr {s : Sig} {own own' : Nat → Ty} (h : ∀ i, i < s.kinds.length → own i = own' i) : typesOf s own = typesOf s own' := by
  unfold typesOf
  have hl : s.types.length ≤ s.kinds.length := by unfold Sig.kinds; simp
  have e := typeFields_congr (own := own) (own' := own') (r := .nil) s.types 0 fun i hi => by rw [Nat.zero_add]; exact h i (by omega)
  rw [e]

/-- New constants, numbered from `k` -/
def news (k m : Nat) (i : Nat) : Ty := if i < m then .con (k + i) else .nil

theorem con_PWF {κ : Kind} {i : Nat} (h : K[i]? = some κ) : PWF U K (.con i) κ := by
  cases κ with
  | ty | con => exact h
  | row ls => exact ⟨ls, h, fun _ h => h⟩

theorem news_ok (ks : List Kind) : OwnOK n U (K ++ ks) ks (news K.length ks.length) := fun i => by
  cases h : ks[i]? with
  | some κ =>
    have hi := (List.getElem?_eq_some_iff.mp h).1
    refine .inl ⟨κ, rfl, ?_⟩
    simp only [news, hi, ite_true]
    exact ⟨con_PWF (by rw [List.getElem?_append_right (by omega), show K.length + i - K.length = i by omega]; exact h), by simp [Ty.unks]⟩
  | none => exact .inr ⟨rfl, by simp only [news, show ¬ i < ks.length from Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp h), ite_false]⟩

theorem news_fill (θ : Nat → Ty) (k m : Nat) : (fun i => (news k m i).fillIn θ) = news k m := funext fun i => by unfold news; split <;> rfl

/-- What the parameter stands for, given the fields -/
def selfOf (s : SigF) (K : List Kind) (Γ : Den) (r : Ty) : Den := mkMod r (s.funs (.bind (typesOf s.sig (news K.length s.kinds.length)) Γ))

theorem selfOf_iff {s : SigF} (hs : s.WF) (hsc : s.Scoped) {Γ d : Den} (hΓ : Γ.WF K) :
    SelfF s K Γ d ↔ s.ArgsWF ∧ ∃ r, r.WF (K ++ s.kinds) (.row s.funLabels) ∧ s.sig.selfW.Is K (envOf Γ) (news K.length s.kinds.length) r ∧ d = selfOf s K Γ r := by
  have e₁ : ∀ i, i < s.kinds.length → Ty.con (K.length + i) = news K.length s.kinds.length i := fun i hi => by simp [news, hi]
  have eT : typesOf s.sig (fun i => .con (K.length + i)) = typesOf s.sig (news K.length s.kinds.length) := typesOf_congr e₁
  unfold SelfF selfOf
  simp only [isMod_iff, Sig.Self_iff, eT]
  constructor
  · rintro ⟨r, h₁, rfl, h₂⟩
    have hw := (Den.IsMod.wf (isMod_iff.mpr rfl)).mp h₂
    rw [SigF.funs_labels] at hw
    exact ⟨SigF.args_of_WF hw.2, r, hw.1, Is_own (fun i hi => e₁ i (Sig.selfW_owns hsc i hi)) h₁, rfl⟩
  · rintro ⟨ha, r, hr, h, rfl⟩
    refine ⟨r, Is_own (fun i hi => (e₁ i (Sig.selfW_owns hsc i hi)).symm) h, rfl, (Den.IsMod.wf (isMod_iff.mpr rfl)).mpr ⟨by rw [SigF.funs_labels]; exact hr, ?_⟩⟩
    -- well-formed, as a pattern without unknowns
    have hT : (typesOf s.sig (news K.length s.kinds.length)).WF (K ++ s.kinds) := by
      have := typesOf_WF (K := K ++ s.kinds) hs.1 (own := news K.length s.kinds.length) fun j hj => by
        have := types_own (s := s.sig) (news_ok (n := 0) (U := fun _ => ([], .ty)) (K := K) s.sig.kinds) hj
        have hj' : j < s.kinds.length := by have : s.sig.types.length ≤ s.sig.kinds.length := by unfold Sig.kinds; simp
                                            exact Nat.lt_of_lt_of_le hj this
        have h₂ := this.1
        rw [show news K.length s.sig.kinds.length j = .con (K.length + j) by simp [news, show j < s.sig.kinds.length from hj']] at h₂
        simp only [news, hj', ite_true]; exact h₂
      exact this
    have key : ∀ {s' : SigF} {Γ' : Den} {K' : List Kind}, Γ'.WF K' → s'.ArgsWF → s'.funLabels.Nodup → (s'.funs Γ').WF K' := by
      intro s'
      induction s' with
      | base _ => exact fun _ _ _ => trivial
      | func l a b s' _ _ ih => exact fun hΓ h hn => ⟨by rw [SigF.funs_labels]; exact (List.nodup_cons.mp hn).1, ⟨h.1, hΓ⟩, ih hΓ h.2 (List.nodup_cons.mp hn).2⟩
    exact key ⟨hT, hΓ.weaken _⟩ ha hs.2.1

abbrev DenShape (K : List Kind) : Shape := fun U _ d => d.PW U K

def selfA (s : SigF) (hs : s.WF) (hsc : s.Scoped) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) : Ask n U (DenShape (K ++ s.kinds)) fun θ d => SelfF s K (Γ.fillIn θ) d :=
  if ha : s.ArgsWF then
    Ask.congr (P := fun θ d => ∃ r : Ty, r.WF (K ++ s.kinds) (.row s.funLabels) ∧ Means K Γ (news K.length s.kinds.length) s.sig.selfW θ r ∧ d = selfOf s K (Γ.fillIn θ) r)
      (fun θ d hθ => by
        rw [selfOf_iff hs hsc (Den.fill_WF hθ hΓ)]; unfold Means; rw [news_fill]
        exact ⟨fun h => ⟨ha, h⟩, fun h => h.2⟩) <|
    AskT.next (P₂ := fun θ r d => d = selfOf s K (Γ.fillIn θ) r) (resolve (List.prefix_append K s.kinds) s.sig.selfW (.row s.funLabels) Γ _ hΓ hΓl (news_ok s.kinds))
      (fun r θ θ₂ d he h => by dsimp only; rw [← Den.fill_low he hΓl]; exact h) fun n' U' S r _ hS hr hlr =>
    have hT := typesOf_PW (n := n') (U := U') (K := K ++ s.kinds) hs.1 (news_ok (K := K) s.sig.kinds)
    have hB : (Den.bind (typesOf s.sig (news K.length s.kinds.length)) (Γ.fillIn S)).PW U' (K ++ s.kinds) := ⟨hT.1, (Den.sub_PW hS hΓ hΓl).of_prefix (List.prefix_append _ _)⟩
    .pure (selfOf s K (Γ.fillIn S) r) (mkMod_PW (by rw [SigF.funs_labels]; exact hr) (SigF.funs_PW hB ha hs.2.1)) (mkMod_low hlr (SigF.funs_low (show (Den.bind _ _).Low n' from ⟨hT.2, Den.sub_low hS hΓl⟩))) fun θ d _ => by
      have e : typesOf s.sig (news K.length s.kinds.length) = (typesOf s.sig (news K.length s.kinds.length)).fillIn θ := by
        have := typesOf_fill (n := n') (U := U') (K := K ++ s.kinds) hs.1 (news_ok (K := K) s.sig.kinds) θ
        rw [news_fill] at this; exact this.symm
      unfold selfOf
      rw [mkMod_fill, SigF.funs_fill, Den.fillIn, ← e, Den.fill_after hS θ hΓ hΓl]
  else .no fun θ d hθ h => ha ((selfOf_iff hs hsc (Den.fill_WF hθ hΓ)).mp h).1

end

end OneML.Principal
