import OneML.FunctorsSig

/-!
# Signatures that stay right when hidden types become known (`docs/inference.md`)

`principal_signature` finds a signature that is right in every later scope. Here it is shown that there is one that is right under *every replacement* of the constants in scope by
types: `stable_signature`. A later scope is the special case where nothing is replaced. This is needed for functors that return functors, since the environment of the inner functor
changes with every call of the outer one.

The proof overlays all types of the body for all replacements by closed types at once. The constants in scope are then among the questions that the overlay asks.
-/

namespace OneML.Principal

open Ty

/-- What is known about an unknown of a signature: it stands for a constant in scope where the functor is defined, or it is open, of a kind, and may mention the first `n` of the
parameters and new types. -/
inductive Use where
  | known (i : Nat)
  | opn (n : Nat) (κ : Kind)

/-- New types, unknowns, and a result. Its constants are the parameters and the new types, from 0. -/
structure StSig where
  news : List Kind
  us : List Use
  res : Den

/-- `f` is a choice for the unknowns, where the constants in scope at the definition are replaced by `s`. -/
def Fills (us : List Use) (s : Nat → Ty) (K₂ ps ns : List Kind) (f : Nat → Ty) : Prop :=
  (∀ j i, us[j]? = some (.known i) → f j = s i) ∧ (∀ j n κ, us[j]? = some (.opn n κ) → (f j).WF (K₂ ++ ps ++ ns) κ ∧ (f j).Below (K₂.length + n)) ∧ ∀ j, us.length ≤ j → f j = .nil

/-- The result for a choice, in the scope `K₂` -/
def at_ (k₂ : Nat) (D : Den) (f : Nat → Ty) : Den := (D.subst (lift 0 k₂)).fillIn f

def StSig.Inst (σ : StSig) (s : Nat → Ty) (K₂ ps ns : List Kind) (b : Den) : Prop :=
  ns = σ.news ∧ ∃ f, Fills σ.us s K₂ ps ns f ∧ b = at_ K₂.length σ.res f

theorem nodup_same {α : Type} (l : List α) : ∃ l' : List α, l'.Nodup ∧ ∀ a, a ∈ l' ↔ a ∈ l := by
  classical
  induction l with
  | nil => exact ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
  | cons a l ih =>
    obtain ⟨l', h, h'⟩ := ih
    by_cases ha : a ∈ l
    · exact ⟨l', h, fun b => by rw [h', List.mem_cons]; exact ⟨.inr, fun h => h.elim (fun e => e ▸ ha) id⟩⟩
    · exact ⟨a :: l', List.nodup_cons.mpr ⟨fun h => ha ((h' a).mp h), h⟩, fun b => by simp [h']⟩

/-- No constant is a type constructor. -/
def NoCon (K : List Kind) : Prop := ∀ k ∈ K, k.NC

theorem NoCon.at {K : List Kind} (h : NoCon K) {j : Nat} {k : Kind} (hj : K[j]? = some k) : k.NC := h k (List.mem_of_getElem? hj)

theorem Ty.WF.good {K : List Kind} {t : Ty} {k : Kind} (hk : k.NC) (h : t.WF K k) : t.Good := by
  cases t with
  | lam _ b => cases k <;> first | exact hk.elim | exact h.elim
  | _ => trivial

theorem Choice.repl {S ms : List Kind} (t : Choice S ms) : Repl ms S t.1 := fun i k h => (t.2 i k h).1

theorem closed_subst {t : Ty} {κ : Kind} (h : t.WF [] κ) (s : Nat → Ty) : t.subst s = t := Ty.subst_id (K := []) (fun i hi => absurd hi (Nat.not_lt_zero i)) h

section
variable {I : Type} [Nonempty I] {L : List String} {K : List Kind}

/-- A family of all replacements overlays to the constant's answer. -/
theorem merge_repl (hK : NoCon K) {φ : (I → Ty) → Ty} {r : I → Choice [] K} (hr : ∀ c, ∃ i, r i = c) {s : Nat → Ty} (hφ : ∀ j, j < K.length → φ (fun i => (r i).1 j) = s j) : ∀ {x : Ty} {k : Kind} {o : Option Nat}, x.WF K k o → x.LabIn L →
    merge L φ (fun i => x.subst (r i).1) = x.subst s
  | .int, _, _, _, _ | .bool, _, _, _, _ | .nil, _, _, _, _ | .bv _ _, _, _, _, _ => merge_atom _ trivial
  | .lam _ a, .con _, _, h, hl => by simp only [Ty.subst, merge_lam]; rw [merge_repl (x := a) hK hr hφ h.2 hl]
  | .app _ _, .ty, _, h, _ => (hK.at h.1.choose_spec.1).elim
  | .con j, k, o, h, _ => by
    have hj : j < K.length := by
      cases k with
      | ty | con _ => exact (List.getElem?_eq_some_iff.mp h).1
      | row _ => obtain ⟨_, h, _⟩ := h; exact (List.getElem?_eq_some_iff.mp h).1
    have hw : (Ty.con j).WF ([] ++ K) k := by cases k <;> exact h
    have hkc : k.NC := by cases k <;> first | trivial | exact (hK.at h).elim
    show merge L φ (fun i => (r i).1 j) = s j
    rw [merge_differ, hφ j hj]
    have hd : Differ L fun c : Choice [] K => c.1 j := by
      have := Cand.differ (S := []) (ms := K) (L := []) (L' := L) (N := []) (x := .con j) ⟨⟨j, hj, by simp [IsVar]⟩, ⟨k, _, hkc, hw⟩, trivial, rfl⟩
      simpa [Ty.subst, apply] using this
    obtain ⟨h₁, h₂, h₃, h₄, h₆, h₇, h₅⟩ := hd
    have all : ∀ {P : Ty → Prop}, (∀ i, P ((r i).1 j)) → ∀ c : Choice [] K, P (c.1 j) := fun h c => by obtain ⟨i, rfl⟩ := hr c; exact h i
    exact ⟨fun ⟨c, hc, h⟩ => h₁ ⟨c, hc, all (P := (· = c)) h⟩, fun h => h₂ (all (P := fun t => ∃ a b, t = .arr a b) h), fun h => h₃ (all (P := fun t => ∃ a, t = .typ a) h),
      fun h => h₄ (all (P := fun t => ∃ a, t = .rcd a) h),
      fun ⟨c, h⟩ => h₆ ⟨c, all (P := fun t => ∃ a, t = .app c a) h⟩, fun ⟨m, h⟩ => h₇ ⟨m, all (P := fun t => ∃ a, t = .lam m a) h⟩, fun ⟨l, hl, h⟩ => h₅ ⟨l, hl, all (P := fun t => (t.look l).isSome) h⟩⟩
  | .arr _ _, .ty, _, h, hl => by simp only [Ty.subst, merge_arr]; rw [merge_repl hK hr hφ h.1 hl.1, merge_repl hK hr hφ h.2 hl.2]
  | .typ a, .ty, _, h, hl => by simp only [Ty.subst, merge_typ]; rw [merge_repl (x := a) hK hr hφ h hl]
  | .rcd a, .ty, _, h, hl => by simp only [Ty.subst, merge_rcd]; rw [merge_repl (x := a) hK hr hφ h hl]
  | .cons l a x, .row ls, _, h, hl => by
    simp only [Ty.subst]
    rw [merge_insert _ hl.1 fun i => look_of_WF (Ty.subst_WF (r i).repl h.2.2.1) List.mem_cons_self, merge_repl hK hr hφ h.2.1 hl.2.1, merge_repl hK hr hφ h.2.2.1 hl.2.2]

theorem repl_uni (hK : NoCon K) {r : I → Choice [] K} {o : Option Nat} : ∀ {x : Ty} {k : Kind}, k.In L → x.WF K k o → x.LabIn L → Uni L [] o (fun i => x.subst (r i).1) k
  | .int, .ty, hk, h, _ => .atom _ _ trivial hk h
  | .bool, .ty, hk, h, _ => .atom _ _ trivial hk h
  | .bv _ _, .ty, hk, h, _ => .atom _ _ trivial hk h
  | .nil, .row _, hk, h, _ => .atom _ _ trivial hk h
  | .con c, .ty, hk, h, _ => Uni.closed _ _ hk fun i => (r i).repl c _ h
  | .con c, .row _, hk, h, _ => Uni.closed _ _ hk fun i => Ty.subst_WF (t := .con c) (r i).repl (o := none) h
  | .arr _ _, .ty, _, h, hl => .arr _ _ (repl_uni hK trivial h.1 hl.1) (repl_uni hK trivial h.2 hl.2)
  | .typ a, .ty, _, h, hl => .typ _ (repl_uni hK (x := a) (k := .ty) trivial h hl)
  | .rcd a, .ty, _, h, hl => .rcd _ (repl_uni hK (x := a) (k := .row []) (by simp [Kind.In]) h hl)
  | .app _ _, .ty, _, h, _ => (hK.at h.1.choose_spec.1).elim
  | .cons l a x, .row ls, hk, h, hl =>
    .row l (fun i => x.subst (r i).1) (fun i => a.subst (r i).1) ls hl.1 h.1 (repl_uni hK (in_cons hl.1 hk) h.2.2.1 hl.2.2) (repl_uni hK trivial h.2.1 hl.2.1)

theorem over_repl (hK : NoCon K) {φ : (I → Ty) → Ty} {r : I → Choice [] K} (hr : ∀ c, ∃ i, r i = c) {s : Nat → Ty} (hφ : ∀ j, j < K.length → φ (fun i => (r i).1 j) = s j) : ∀ {d : Den}, d.WF K → d.LabIn L →
    Over L φ (fun i => d.subst (r i).1) (d.subst s)
  | .sm t, h, hl => by
    have := Over.sm (L := L) (φ := φ) (fun i => t.subst (r i).1) (f := fun i => (Den.sm t).subst (r i).1) fun _ => rfl
    rwa [merge_repl hK hr hφ (k := .ty) (x := t) h hl] at this
  | .tc m t, h, hl => by
    have := Over.tc (L := L) (φ := φ) m (fun i => t.subst (r i).1) [] (f := fun i => (Den.tc m t).subst (r i).1) (fun _ => rfl) (repl_uni hK trivial h hl)
    rwa [merge_repl hK hr hφ (x := t) (k := .ty) h hl] at this
  | .mod x b, h, hl => by
    have := Over.mod (L := L) (φ := φ) (fun i => x.subst (r i).1) _ (f := fun i => (Den.mod x b).subst (r i).1) (fun _ => rfl) (over_repl hK hr hφ h.2 hl.2)
    rwa [merge_repl hK hr hφ h.1 hl.1] at this
  | .fct s e Γ, h, hl => .fct s e _ hl.1 hl.2.1 (fun _ => rfl) (over_repl hK hr hφ h.2 hl.2.2)
  | .poly e Γ a, h, hl => .poly e _ _ hl.1 (fun _ => rfl) (over_repl hK hr hφ h.1 hl.2.1) (over_repl hK hr hφ h.2 hl.2.2)
  | .nil, _, _ => .nil fun _ => rfl
  | .tail k, _, _ => .tail k fun _ => rfl
  | .bind _ _, h, hl => .bind _ _ (fun _ => rfl) (over_repl hK hr hφ h.1 hl.1) (over_repl hK hr hφ h.2 hl.2)
  | .field l _ _, h, hl => .field l _ _ hl.1 (fun _ => rfl) (over_repl hK hr hφ h.2.1 hl.2.1) (over_repl hK hr hφ h.2.2 hl.2.2)

/-- What is well-kinded for all replacements of a constant is so for the constant's kind. -/
theorem repl_kind {N : List Kind} {j : Nat} {k₀ κ : Kind} (hc : k₀.NC) (hκ : κ.NC) (hj : K[j]? = some k₀) (h : ∀ c : Choice [] K, (c.1 j).WF N κ)
    {t : Ty} {K₂ : List Kind} (ht : t.WF K₂ k₀) : t.WF K₂ κ := by
  have use : ∀ a : Ty, a.WF [] k₀ → a.WF N κ := fun a ha => by
    have := h ⟨choose1 K j a, choose1_ok fun k' h' => by rw [hj] at h'; cases h'; exact ⟨ha, ha.good hc⟩⟩
    simpa [choose1] using this
  cases k₀ with
  | con => exact hc.elim
  | ty =>
    cases κ with
    | ty => exact ht
    | row ls => exact (use .int trivial).elim
    | con => exact hκ.elim
  | row ls₀ =>
    cases κ with
    | ty => exact (use .nil trivial).elim
    | row ls => exact ht.mono_row fun l hl => Classical.byContradiction fun hn => (use (.cons l .int .nil) ⟨hn, trivial, trivial, trivial⟩).1 hl
    | con => exact hκ.elim

end

open Classical in
/-- **Stable signatures.** A functor definition that has a type has a signature that is right under every replacement `s` of the constants in scope. None of them may be a type
constructor: if `t` becomes `λa. int`, then `t int` and `t bool` become equal, and the body may get types that it did not have. -/
theorem stable_signature {s : SigF} {e : ExpF} {Γ : Den} {K : List Kind} (hK : NoCon K) (hs : s.WF) (hΓ : Γ.WF K) (h₀ : ∃ ns b, Body s e Γ K ns b) :
    ∃ σ : StSig, (∀ j j' i : Nat, σ.us[j]? = some (Use.known i) → σ.us[j']? = some (Use.known i) → j = j') ∧ (∀ j i : Nat, σ.us[j]? = some (Use.known i) → i < K.length) ∧
      (∀ n κ, Use.opn n κ ∈ σ.us → κ.NC) ∧
      σ.res.Cs (· < (s.kinds ++ σ.news).length) ∧
      ∀ (K₂ : List Kind) (r : Nat → Ty), Repl K K₂ r → ∀ ns b, Body s e (Γ.subst r) K₂ ns b ↔ σ.Inst r K₂ s.kinds ns b := by
  obtain ⟨ns₀, b₀, p₀₀, hself₀, hty₀⟩ := h₀
  have hwp₀₀ : p₀₀.WF (K ++ s.kinds) := hself₀.choose_spec.2.2
  -- all types of the body for all replacements by closed types
  let I := { q : Choice [] K × List Kind × Den // Body s e (Γ.subst q.1.1) [] q.2.1 q.2.2 }
  have hall : ∀ c : Choice [] K, ∃ i : I, i.1.1 = c := fun c => by
    have h₁ := SelfF_subst c.repl hΓ hs (β := .tail false) trivial hself₀
    have h₂ := typing_subst hty₀ (Repl.up c.repl s.kinds) ⟨hwp₀₀, hΓ.weaken _⟩
    rw [Den.subst, Den.subst_congr up_old hΓ] at h₂
    exact ⟨⟨(c, _, _), _, h₁, h₂⟩, rfl⟩
  haveI : Nonempty I := (hall pick).elim fun i _ => ⟨i⟩
  let rr : I → Choice [] K := fun i => i.1.1
  let L := s.collect ++ (e.collect ++ Γ.labs)
  have hsL : s.All L := SigF.all_of fun l hl => List.mem_append_left _ hl
  have heL : e.All L := ExpF.all_of fun l hl => List.mem_append_right _ (List.mem_append_left _ hl)
  have hΓL : Γ.LabIn L := Den.labIn_of fun l hl => List.mem_append_right _ (List.mem_append_right _ hl)
  have hΓi : ∀ i : I, (Γ.subst (rr i).1).WF [] := fun i => Den.subst_WF (rr i).repl hΓ
  obtain ⟨p, hp⟩ := ch fun i : I => i.2
  have hwp : ∀ i, (p i).WF ([] ++ s.kinds) := fun i => (hp i).1.choose_spec.2.2
  let φ₀ : (I → Ty) → Ty := fun f => f pick
  have hv₀ : ∀ K', Valid L φ₀ K' := fun K' => ⟨Nat.zero_le _, fun f k _ h => h pick, fun f n _ h => h pick⟩
  obtain ⟨Γ₀, hΓ₀⟩ : ∃ Γ₀, Over L φ₀ (fun i => Γ.subst (rr i).1) Γ₀ := ⟨_, over_repl (φ := φ₀) hK (s := (rr pick).1) hall (fun _ _ => rfl) hΓ hΓL⟩
  obtain ⟨p₀, hp₀, _⟩ := selfC hsL hs (hv₀ []) hΓ₀ hΓi (hv₀ _) (Agree.refl _ _) (.tail false fun _ => rfl) (fun _ => trivial) fun i => (hp i).1
  obtain ⟨n, hn, hw, h₁⟩ := typing_merges L I e ([] ++ s.kinds) φ₀ (fun i => .bind (p i) (Γ.subst (rr i).1)) _ 0 heL (hv₀ _) (.bind _ _ (fun _ => rfl) hp₀ hΓ₀)
    (fun i => ⟨hwp i, (hΓi i).weaken _⟩) (fun i => i.1.2.1) (fun i => i.1.2.2) fun i => (hp i).2
  obtain ⟨D₀, hD₀, _⟩ := h₁ φ₀ (hv₀ _) (Agree.refl _ _)
  obtain ⟨F₀, hF₀, hfill₀⟩ := hD₀.questions hw
  obtain ⟨F, hFn, hFm⟩ := nodup_same F₀
  have hF : ∀ g ∈ F, ∃ k : Kind, k.In L ∧ ∀ i, (g i).WF ([] ++ s.kinds ++ n) k := fun g hg => hF₀ g ((hFm g).mp hg)
  have hfill : ∀ (u : (I → Ty) → Ty) (s : Nat → Ty) (φ : (I → Ty) → Ty), (∀ g, ∃ j, u g = .unk j) → (∀ g ∈ F, (u g).fillIn s = φ g) → ∀ d, Over L u (fun i : I => i.1.2.2) d → Over L φ _ (d.fillIn s) :=
    fun u s φ hu h => hfill₀ u s φ hu fun g hg => h g ((hFm g).mpr hg)
  have hc : ∀ g : I → Ty, ∃ c : Nat × Kind, g ∈ F → (∀ i, (g i).WF ([] ++ s.kinds ++ n) c.2 ∧ (g i).Below c.1) ∧
      (∀ m, (∀ i, (g i).Below m) → c.1 ≤ m) ∧ ∀ (k : Kind), k.In L → (∀ i, (g i).WF ([] ++ s.kinds ++ n) k) → ∀ (K' : List Kind) (t : Ty), t.WF K' c.2 → t.WF K' k := fun g => by
    by_cases hg : g ∈ F
    · obtain ⟨c, hc⟩ := common (L := L) g (hF g hg); exact ⟨c, fun _ => hc⟩
    · exact ⟨(0, .ty), fun h => absurd h hg⟩
  let q : (I → Ty) → Nat × Kind := fun g => (hc g).choose
  have hq := fun g => (hc g).choose_spec
  have hqc : ∀ g ∈ F, (q g).2.NC := fun g hg => by
    obtain ⟨k, hk, hw⟩ := hF g hg
    cases h : (q g).2 with
    | ty | row _ => trivial
    | con m =>
    have := (hq g hg).2.2 k hk hw [.con m] (.con 0) (by rw [show (hc g).choose.2 = _ from h]; rfl)
    cases k with
    | con _ => exact hk.elim
    | ty => cases this
    | row _ => obtain ⟨_, h, _⟩ := this; simp at h
  have hj : ∀ g : I → Ty, ∃ j, g ∈ F → F[j]? = some g := fun g => by
    by_cases hg : g ∈ F
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hg; exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => absurd h hg⟩
  let u : (I → Ty) → Ty := fun g => .unk (hj g).choose
  have hu : ∀ g, ∃ j, u g = .unk j := fun g => ⟨_, rfl⟩
  obtain ⟨D, hD⟩ := hD₀.change u
  let N := [] ++ s.kinds ++ n
  have hN : N.length = (s.kinds ++ n).length := by simp [N]
  have hDC : D.Cs (· < N.length) := hD.cs (fun f _ => by show Ty.Cs _ (.unk _); trivial) fun i => Den.cs_of_WF (hw i)
  -- families that stand for a constant in scope
  let var : Nat → I → Ty := fun j i => (rr i).1 j
  have var_inj : ∀ {j j'}, j < K.length → j' < K.length → var j = var j' → j = j' := fun {j j'} hj hj' h => by
    have cand : ∀ {x}, x < K.length → Cand [] [] (fun c : Choice [] K => c.1 x) (.con x) := fun {x} hx => by
      refine ⟨⟨x, hx, by simp [IsVar]⟩, ⟨_, none, hK.at (List.getElem?_eq_getElem hx), con_WF (List.getElem?_eq_getElem hx)⟩, trivial, ?_⟩
      funext c; simp [Ty.subst, apply]
    have e : (fun c : Choice [] K => c.1 j) = fun c => c.1 j' := funext fun c => by
      obtain ⟨i, hi⟩ := hall c; have := congrFun h i; simp only [var, rr, hi] at this; exact this
    rcases (cand hj).same (e ▸ cand hj') with h | ⟨_, _, _, h, _⟩
    · exact Ty.con.inj h
    · cases h
  let use : (I → Ty) → Use := fun g => if h : ∃ j, j < K.length ∧ g = var j then .known h.choose else .opn (q g).1 (q g).2
  have use_known : ∀ {g i}, use g = .known i → i < K.length ∧ g = var i := fun {g i} h => by
    simp only [use] at h; split at h
    · next h' => cases h; exact h'.choose_spec
    · cases h
  have use_var : ∀ {j}, j < K.length → use (var j) = .known j := fun {j} hj => by
    have h : ∃ j', j' < K.length ∧ var j = var j' := ⟨j, hj, rfl⟩
    simp only [use, h, dite_true]; rw [← var_inj hj h.choose_spec.1 h.choose_spec.2]
  have use_open : ∀ {g n κ}, use g = .opn n κ → (¬ ∃ j, j < K.length ∧ g = var j) ∧ (q g).1 = n ∧ (q g).2 = κ := fun {g n κ} h => by
    simp only [use] at h; split at h
    · cases h
    · next h' => cases h; exact ⟨h', rfl, rfl⟩
  refine ⟨⟨n, F.map use, D⟩, fun j j' i h h' => ?_, fun j i h => ?_, fun n κ h => ?_, by rw [← hN]; exact hDC, fun K₂ r hr ns b => ?_⟩
  · simp only [List.getElem?_map, Option.map_eq_some_iff] at h h'
    obtain ⟨g, hg, h⟩ := h; obtain ⟨g', hg', h'⟩ := h'
    have e : g = g' := (use_known h).2.trans (use_known h').2.symm
    subst e
    exact (List.getElem?_inj (List.getElem?_eq_some_iff.mp hg).1 hFn).mp (hg.trans hg'.symm)
  · simp only [List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨g, _, h⟩ := h; exact (use_known h).1
  · obtain ⟨g, hg, h⟩ := List.mem_map.mp h; obtain ⟨_, _, rfl⟩ := use_open h; exact hqc g hg
  let m := K₂.length; let w := (s.kinds ++ n).length
  have hRd : Repl ([] ++ K₂ ++ s.kinds ++ n) (N ++ K₂) (ren (toDef 0 m w)) := toDef_repl (K := [])
  have hRc : Repl (N ++ K₂) ([] ++ K₂ ++ s.kinds ++ n) (ren (toCall 0 m w)) := toCall_repl (K := [])
  have hΓr : (Γ.subst r).WF K₂ := Den.subst_WF hr hΓ
  have hDlift : D.subst (lift 0 K₂.length) = D.subst (ren (toCall 0 m w)) := by
    refine Den.subst_congr_cs (fun i hi => ?_) hDC
    rw [hN] at hi
    simp only [lift, ren, toCall, m, w, Nat.not_lt_zero, ite_false, Nat.zero_add, hi, ite_true]
  constructor
  · -- a type of the body is a result of the signature
    rintro ⟨p', hself, hty⟩
    have hwp' : p'.WF (K₂ ++ s.kinds) := hself.choose_spec.2.2
    have hwb := typing_WF hty ⟨hwp', hΓr.weaken _⟩
    -- all replacements of the constants of the call by closed types
    have hs₁ : ∀ t : Choice [] K₂, Repl K₂ [] t.1 := fun t => t.repl
    let comp : Choice [] K₂ → Choice [] K := fun t => ⟨fun i => (r i).subst t.1, fun i k hi => ⟨Ty.subst_WF t.repl (hr i k hi), (Ty.subst_WF t.repl (hr i k hi)).good (hK.at hi)⟩⟩
    have hΓs : ∀ t : Choice [] K₂, (Γ.subst r).subst t.1 = Γ.subst (comp t).1 := fun t => Den.subst_subst hr t.repl hΓ
    have mem : ∀ t : Choice [] K₂, Body s e (Γ.subst (comp t).1) [] ns (b.subst (up (K₂ ++ s.kinds).length ([] ++ s.kinds).length (up K₂.length 0 t.1))) := fun t => by
      have h₂ := SelfF_subst (hs₁ t) hΓr hs (β := .tail false) trivial hself
      have h₃ := typing_subst hty ((hs₁ t).up s.kinds) ⟨hwp', hΓr.weaken _⟩
      rw [hΓs] at h₂
      rw [Den.subst, Den.subst_congr up_old hΓr, hΓs] at h₃
      exact ⟨_, h₂, h₃⟩
    obtain rfl : ns = n := hn ⟨(comp pick, ns, _), mem pick⟩
    refine ⟨rfl, ?_⟩
    have hwb' : b.WF ([] ++ K₂ ++ s.kinds ++ ns) := hwb
    let bd := b.subst (ren (toDef 0 m w))
    have hwbd : bd.WF (N ++ K₂) := Den.subst_WF hRd hwb'
    have hKN : ∃ rest, N = [] ++ rest := ⟨s.kinds ++ ns, by simp [N]⟩
    have hl : (s.kinds ++ ns).length = s.kinds.length + ns.length := List.length_append
    have hmem : ∀ t : Choice [] K₂, bd.subst (apply N.length t) = b.subst (up (K₂ ++ s.kinds).length ([] ++ s.kinds).length (up K₂.length 0 t.1)) := fun t => by
      rw [Den.subst_subst hRd (apply_repl hKN t) hwb']
      refine Den.subst_congr (fun i hi => ?_) hwb
      simp only [List.length_append] at hi
      show apply N.length t (toDef 0 m w i) = _
      by_cases h₂ : i < K₂.length
      · simp only [apply, toDef, up, hN, List.length_append, List.length_nil, m, w, h₂, ite_true, ite_false, Nat.not_lt_zero, Nat.zero_add,
          show ¬ i + (s.kinds.length + ns.length) < s.kinds.length + ns.length by omega, show i < K₂.length + s.kinds.length by omega]
        exact congrArg t.1 (by omega)
      · by_cases h₃ : i < K₂.length + s.kinds.length
        · simp only [apply, toDef, up, hN, List.length_append, List.length_nil, m, w, h₂, h₃, ite_true, ite_false, Nat.not_lt_zero, Nat.zero_add,
            show i - K₂.length < s.kinds.length + ns.length by omega]; congr 1
        · simp only [apply, toDef, up, hN, List.length_append, List.length_nil, m, w, h₂, h₃, ite_true, ite_false, Nat.not_lt_zero, Nat.zero_add,
            show i - K₂.length < s.kinds.length + ns.length by omega]; congr 1; omega
    let it : Choice [] K₂ → I := fun t => ⟨(comp t, ns, bd.subst (apply N.length t)), by rw [hmem]; exact mem t⟩
    let ft : Choice [] K₂ → Nat → Ty := fun t j => match F[j]? with | some g => g (it t) | none => .nil
    have hft : ∀ t, bd.subst (apply N.length t) = D.fillIn (ft t) := fun t =>
      (Over.proj (it t) (hfill u (ft t) (fun f => f (it t)) hu (fun g hg => by
        show (match F[(hj g).choose]? with | some g => g (it t) | none => .nil) = g (it t); rw [(hj g).choose_spec hg]) D hD) hw).symm
    let L' := bd.labs ++ (D.labs ++ (List.range K.length).flatMap fun i => ((r i).subst (ren (toDef 0 m w))).labs)
    let f' : Nat → Ty := fun j => merge L' (decode L' N) fun t => ft t j
    have eq : bd = D.fillIn f' := by
      exact den_read (S := []) (L := L') hKN hft hwbd (Den.labIn_of fun l hl => List.mem_append_left _ hl) (Den.labIn_of fun l hl => List.mem_append_right _ (List.mem_append_left _ hl))
    have hb : b = (D.subst (ren (toCall 0 m w))).fillIn fun j => (f' j).subst (ren (toCall 0 m w)) := by
      rw [← Den.fillIn_ren (K := N ++ K₂) _ (by rw [← eq]; exact hwbd), ← eq, Den.subst_subst hRd hRc hwb']
      refine (Den.subst_id (fun i hi => ?_) hwb).symm
      simp only [List.length_append] at hi
      show Ty.con _ = _; rw [toCall_toDef (by simp only [m, w, List.length_append]; omega)]
    refine ⟨_, ⟨fun j i hji => ?_, fun j c κ hjc => ?_, fun j hjl => ?_⟩, by rw [at_, hDlift]; exact hb⟩
    · -- a constant of the definition
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hji
      obtain ⟨g, hg, hu'⟩ := hji
      obtain ⟨hi, rfl⟩ := use_known hu'
      obtain ⟨k₀, hk₀⟩ : ∃ k, K[i]? = some k := ⟨_, List.getElem?_eq_getElem hi⟩
      have hri : (r i).WF ([] ++ K₂ ++ s.kinds ++ ns) k₀ := ((hr i k₀ hk₀).weaken _).weaken _
      let x := (r i).subst (ren (toDef 0 m w))
      have hx : x.WF (N ++ K₂) k₀ := Ty.subst_WF hRd hri
      have hfj : (fun t => ft t j) = fun t : Choice [] K₂ => x.subst (apply N.length t) := funext fun t => by
        simp only [ft, hg, x]
        rw [Ty.subst_subst hRd (apply_repl hKN t) hri]
        show (r i).subst t.1 = _
        refine Ty.subst_congr (fun c hc => ?_) (hr i k₀ hk₀)
        show t.1 c = apply N.length t (toDef 0 m w c)
        simp only [apply, toDef, hN, m, w, hc, ite_true, ite_false, Nat.not_lt_zero, Nat.zero_add, show ¬ c + (s.kinds ++ ns).length < (s.kinds ++ ns).length by omega]
        exact congrArg t.1 (by omega)
      show (merge L' (decode L' N) fun t => ft t j).subst _ = r i
      rw [hfj, merge_decode hKN (hK.at hk₀) hx (Ty.labIn_of fun l hl => List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hl⟩))),
        Ty.subst_subst hRd hRc hri]
      refine Ty.subst_id (fun c hc => ?_) hri
      simp only [List.length_append, List.length_nil] at hc
      show Ty.con _ = _; rw [toCall_toDef (by simp only [m, w, List.length_append]; omega)]
    · simp only [List.getElem?_map, Option.map_eq_some_iff] at hjc
      obtain ⟨g, hg, hu'⟩ := hjc
      obtain ⟨_, rfl, rfl⟩ := use_open hu'
      have hgF := List.mem_of_getElem? hg
      have hgi := (hq g hgF).1
      have hfj : ∀ t, ft t j = g (it t) := fun t => by simp only [ft, hg]
      have hwf : (f' j).WF (N ++ K₂) (q g).2 :=
        merge_WF₃ (fun g κ hκ h => decode_WF g κ hκ h) _ _ (hqc g hgF) fun t => by rw [hfj]; exact (hgi (it t)).1
      refine ⟨Ty.subst_WF hRc hwf, ?_⟩
      have hcs : (f' j).Cs fun c => c < (q g).1 ∨ (N.length ≤ c ∧ c < N.length + K₂.length) :=
        merge_cs₂ (fun _ => .inl) (fun g h => decode_cs g h) _ fun t => by rw [hfj]; exact cs_of_below (hgi (it t)).2
      refine below_of_cs (cs_ren (fun c hc => ?_) hcs)
      have hcl : (q g).1 ≤ N.length := (hq g hgF).2.1 _ fun i => below_of_WF (hgi i).1
      simp only [toCall, List.length_append, m, w, hN, hl, Nat.not_lt_zero, ite_false, Nat.zero_add] at *
      split <;> omega
    · have : F[j]? = none := List.getElem?_eq_none (by simpa using hjl)
      show (merge L' (decode L' N) fun t => ft t j).subst _ = _
      rw [show (fun t => ft t j) = fun _ => .nil from funext fun t => by simp only [ft, this], merge_atom _ (c := .nil) trivial]; rfl
  · -- a result of the signature is a type of the body
    rintro ⟨hns, f, ⟨hfk, hf, hf₀⟩, rfl⟩
    simp only at hns
    subst hns
    have hl : (s.kinds ++ ns).length = s.kinds.length + ns.length := List.length_append
    let P : (I → Ty) → Prop := fun g => ∃ j, j < K.length ∧ g = var j
    let vr : (I → Ty) → Ty := fun g => if h : P g then r h.choose else .nil
    have vr_var : ∀ {j}, j < K.length → vr (var j) = r j := fun {j} hj => by
      have h : P (var j) := ⟨j, hj, rfl⟩
      simp only [vr, h, dite_true]; rw [← var_inj hj h.choose_spec.1 h.choose_spec.2]
    have var_closed : ∀ {j}, j < K.length → ∀ (i : I) (x : Nat → Ty), (var j i).subst x = var j i := fun {j} hj i x => by
      obtain ⟨k₀, hk₀⟩ : ∃ k, K[j]? = some k := ⟨_, List.getElem?_eq_getElem hj⟩
      exact closed_subst ((rr i).repl j k₀ hk₀) x
    -- the types of the body, in the scope of the call
    have hcon : Repl [] K₂ (fun i => .con i) := fun i k hi => by simp at hi
    have hΓc : ∀ i : I, (Γ.subst (rr i).1).subst (fun i => .con i) = Γ.subst (rr i).1 := fun i => Den.subst_id (K := []) (fun _ _ => rfl) (hΓi i)
    let p₂ : I → Den := fun i => (p i).subst (up ([] : List Kind).length K₂.length fun i => .con i)
    have hp₂ : ∀ i, SelfF s K₂ (Γ.subst (rr i).1) (p₂ i) := fun i => by have := SelfF_subst hcon (hΓi i) hs (β := .tail false) trivial (hp i).1; rwa [hΓc] at this
    have hwp₂ : ∀ i, (p₂ i).WF (K₂ ++ s.kinds) := fun i => (hp₂ i).choose_spec.2.2
    have hb₂ : ∀ i : I, Typing.has e (K₂ ++ s.kinds) (.bind (p₂ i) (Γ.subst (rr i).1)) i.1.2.1 (i.1.2.2.subst (ren (toCall 0 m w))) := fun i => by
      have h₃ := typing_subst (hp i).2 (hcon.up s.kinds) ⟨hwp i, (hΓi i).weaken _⟩
      rw [Den.subst, Den.subst_congr up_old (hΓi i), hΓc] at h₃
      have : i.1.2.2.subst (up ([] ++ s.kinds).length (K₂ ++ s.kinds).length (up ([] : List Kind).length K₂.length fun i => .con i)) = i.1.2.2.subst (ren (toCall 0 m w)) := by
        refine Den.subst_congr (fun c hc => ?_) (hw i)
        simp only [List.length_append, List.length_nil] at hc
        simp only [up, ren, toCall, List.length_append, List.length_nil, m, w]
        split <;> (try split) <;> (try split) <;> first | rfl | omega | (congr 1; omega)
      rwa [this] at h₃
    -- the answer for a family: what replaces the constant, the instance's choice, or anything
    let back : (I → Ty) → I → Ty := fun g i => (g i).subst (ren (toDef 0 m w))
    let φ : (I → Ty) → Ty := fun g => if P g then vr g else if back g ∈ F then f (hj (back g)).choose else g pick
    have hφv : ∀ j, j < K.length → φ (var j) = r j := fun j hj => by
      show (ite _ _ _ : Ty) = _; rw [ite_eq_left ⟨j, hj, rfl⟩, vr_var hj]
    have back_var : ∀ {j}, j < K.length → back (var j) = var j := fun hj => funext fun i => var_closed hj i _
    have hfP : ∀ {g}, g ∈ F → P g → f (hj g).choose = vr g := fun {g} hg hP => by
      obtain ⟨j, hj', rfl⟩ := hP
      rw [vr_var hj']; exact hfk _ _ (by rw [List.getElem?_map, (hj _).choose_spec hg]; exact congrArg some (use_var hj'))
    have hf' : ∀ {g}, g ∈ F → ¬ P g → (f (hj g).choose).WF (K₂ ++ s.kinds ++ ns) (q g).2 ∧ (f (hj g).choose).Below (K₂.length + (q g).1) := fun {g} hg hP =>
      hf _ _ _ (by rw [List.getElem?_map, (hj g).choose_spec hg]; show some (use g) = _; simp only [use]; rw [dite_eq_right hP])
    have hvr : ∀ {g κ}, κ.NC → P g → ∀ {M : List Kind}, (∀ i, (g i).WF M κ) → (vr g).WF K₂ κ := fun {g κ} hκ hP {M} h => by
      obtain ⟨j, hj', rfl⟩ := hP
      obtain ⟨k₀, hk₀⟩ : ∃ k, K[j]? = some k := ⟨_, List.getElem?_eq_getElem hj'⟩
      rw [vr_var hj']
      exact repl_kind (hK.at hk₀) hκ hk₀ (fun c => by obtain ⟨i, rfl⟩ := hall c; exact h i) (hr j k₀ hk₀)
    have below : ∀ g ∈ F, ∀ i, (g i).Below N.length := fun g hg i => below_of_WF ((hq g hg).1 i).1
    have hwfφ : ∀ (g : I → Ty) κ, κ.In L → (∀ i, (g i).WF (K₂ ++ s.kinds ++ ns) κ) → (φ g).WF (K₂ ++ s.kinds ++ ns) κ := fun g κ hκ h => by
      show (ite _ _ _ : Ty).WF _ _
      split
      · next hP => exact ((hvr (hκ.nc) hP h).weaken _).weaken _
      · next hP =>
        split
        · next hg =>
          have hP' : ¬ P (back g) := fun ⟨j, hj', e⟩ => hP ⟨j, hj', by
            rw [← back_var hj'] at e
            funext i
            have hi := congrFun e i
            have e₁ : ((g i).subst (ren (toDef 0 m w))).subst (ren (toCall 0 m w)) = g i :=
              ren_back (K := [] ++ K₂ ++ s.kinds ++ ns) (fun c hc => toCall_toDef (by simp only [List.length_append, List.length_nil] at hc; simp only [m, w, hl]; omega)) (h i)
            rw [← e₁, show (g i).subst (ren (toDef 0 m w)) = var j i from hi.trans (var_closed hj' i _), var_closed hj']⟩
          exact (hq _ hg).2.2 κ hκ (fun i => (Ty.subst_WF hRd (h i)).strengthen (below _ hg i)) _ _ (hf' hg hP').1
        · exact h pick
    have hvφ : Valid L φ (K₂ ++ s.kinds ++ ns) K₂.length := by
      refine ⟨by simp only [List.length_append]; omega, hwfφ, fun g c hc h => ?_⟩
      show (ite _ _ _ : Ty).Below _
      split
      · next hP =>
        obtain ⟨j, hj', rfl⟩ := hP
        obtain ⟨k₀, hk₀⟩ : ∃ k, K[j]? = some k := ⟨_, List.getElem?_eq_getElem hj'⟩
        rw [vr_var hj']; exact (below_of_WF (hr j k₀ hk₀)).mono hc
      · next hP =>
        split
        · next hg =>
          by_cases hP' : P (back g)
          · rw [hfP hg hP']
            obtain ⟨j, hj', e⟩ := hP'
            obtain ⟨k₀, hk₀⟩ : ∃ k, K[j]? = some k := ⟨_, List.getElem?_eq_getElem hj'⟩
            rw [e, vr_var hj']; exact (below_of_WF (hr j k₀ hk₀)).mono hc
          · have hle : (q (back g)).1 ≤ c - K₂.length := by
              refine (hq _ hg).2.1 _ fun i => below_of_cs ?_
              have h₁ := cs_ren (C' := fun x => ∃ y, y < c ∧ x = toDef 0 m w y) (r := toDef 0 m w) (fun y hy => ⟨y, hy, rfl⟩) (cs_of_below (h i))
              refine Ty.Cs.and (fun x hx hx' => ?_) h₁ (cs_of_below (below _ hg i))
              obtain ⟨y, hy, rfl⟩ := hx
              simp only [hN, toDef, m, w, hl, Nat.not_lt_zero, ite_false, Nat.zero_add] at *
              split at hx' <;> split <;> omega
            refine (hf' hg hP').2.mono ?_
            omega
        · exact h pick
    have hbase : K₂.length ≤ (K₂ ++ s.kinds).length := by simp
    have hv₂ := hvφ.prefix hbase
    have hΓ' : Over L φ (fun i => Γ.subst (rr i).1) (Γ.subst r) := over_repl hK hall hφv hΓ hΓL
    have hwΓ₂ : ∀ i : I, (Γ.subst (rr i).1).WF K₂ := fun i => by have := (hΓi i).weaken K₂; simpa using this
    obtain ⟨p', hp', hself'⟩ := selfC hsL hs (hv₂.prefix (Nat.le_refl _)) hΓ' hwΓ₂ hv₂ (Agree.refl _ _) (.tail false fun _ => rfl) (fun _ => trivial) hp₂
    obtain ⟨n', hn', _, h₂⟩ := typing_merges L I e (K₂ ++ s.kinds) φ (fun i => .bind (p₂ i) (Γ.subst (rr i).1)) _ K₂.length heL hv₂ (.bind _ _ (fun _ => rfl) hp' hΓ')
      (fun i => ⟨hwp₂ i, (hwΓ₂ i).weaken _⟩) (fun i => i.1.2.1) _ hb₂
    obtain rfl : n' = ns := (hn' pick).symm.trans (hn pick)
    obtain ⟨d', hd', hty⟩ := h₂ φ hvφ (Agree.refl _ _)
    -- the overlay is the instance
    let s₂ : Nat → Ty := fun j => (f j).subst (ren (toDef 0 m w))
    let ψ : (I → Ty) → Ty := fun g => if P g then (vr g).subst (ren (toDef 0 m w)) else if g ∈ F then s₂ (hj g).choose else g pick
    have hψ : Over L ψ (fun i : I => i.1.2.2) (D.fillIn s₂) := hfill u s₂ ψ hu (fun g hg => by
      show s₂ _ = ite _ _ _
      split
      · next hP => simp only [s₂]; rw [hfP hg hP]
      · first | rfl | rw [ite_eq_left hg]) D hD
    have hinv : ∀ i, i < N.length → toDef 0 m w (toCall 0 m w i) = i := fun i hi => toDef_toCall (by rw [hN] at hi; simp only [w]; omega)
    have hinv' : ∀ i, i < ([] ++ K₂ ++ s.kinds ++ n').length → toCall 0 m w (toDef 0 m w i) = i := fun i hi =>
      toCall_toDef (by simp only [List.length_append, List.length_nil] at hi; simp only [m, w, hl]; omega)
    have hφψ : ∀ (g : I → Ty) κ, (∀ i, (g i).WF N κ) → φ (fun i => (g i).subst (ren (toCall 0 m w))) = (ψ g).subst (ren (toCall 0 m w)) := fun g κ h => by
      have e : back (fun i => (g i).subst (ren (toCall 0 m w))) = g := funext fun i => ren_back hinv (h i)
      by_cases hP : P g
      · obtain ⟨j, hj', rfl⟩ := hP
        obtain ⟨k₀, hk₀⟩ : ∃ k, K[j]? = some k := ⟨_, List.getElem?_eq_getElem hj'⟩
        rw [show (fun i => (var j i).subst (ren (toCall 0 m w))) = var j from funext fun i => var_closed hj' i _, hφv j hj']
        show _ = (ite _ _ _ : Ty).subst _
        rw [ite_eq_left ⟨j, hj', rfl⟩, vr_var hj']
        exact (ren_back (K := [] ++ K₂ ++ s.kinds ++ n') hinv' (((hr j k₀ hk₀).weaken _).weaken _)).symm
      · have hP' : ¬ P (fun i => (g i).subst (ren (toCall 0 m w))) := fun ⟨j, hj', e'⟩ => hP ⟨j, hj', by rw [← e, e', back_var hj']⟩
        simp only [φ, ψ, e, hP, hP', ite_false]
        split
        · next hg => exact (ren_back hinv' (hf' hg hP).1).symm
        · rfl
    have hψ₀ : ∀ (g : I → Ty) κ, κ.In L → (∀ i, (g i).WF N κ) → (ψ g).WF (N ++ K₂) κ := fun g κ hκ h => by
      show (ite _ _ _ : Ty).WF _ _
      split
      · next hP => exact Ty.subst_WF hRd (((hvr hκ.nc hP h).weaken _).weaken _)
      · next hP =>
        split
        · next hg => exact Ty.subst_WF hRd ((hq g hg).2.2 κ hκ h _ _ (hf' hg hP).1)
        · exact (h pick).weaken _
    have happ : ∀ c m : Nat, N[c]? = some (.con m) → (N ++ K₂)[c]? = some (.con m) := fun c _ hc => by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]; exact hc
    have hψw : ∀ (o : Option Nat) (g : I → Ty) κ, Uni L N o g κ → (merge L ψ g).WF (N ++ K₂) κ o := fun o g κ h =>
      merge_uni₂ (K := N) hψ₀ (fun c κ _ _ h => h.weaken _) happ h
    have hover := hψ.ren hinv (fun i k hi => hRc i k (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi)) hφψ hψw hw
    have hres : (D.fillIn s₂).subst (ren (toCall 0 m w)) = (D.subst (ren (toCall 0 m w))).fillIn f := by
      have hwD : (D.fillIn s₂).WF (N ++ K₂) := by
        have : ∀ {d : Den}, Over L ψ (fun i : I => i.1.2.2) d → d.WF (N ++ K₂) := fun h => h.wf₂ (merge_WF₂ (K := N) hψ₀ (fun c κ _ _ h => (h pick).weaken _) happ) hψw hw
        exact this hψ
      rw [Den.fillIn_ren _ hwD]
      congr 1; funext j
      show ((f j).subst _).subst _ = f j
      cases hg : F[j]? with
      | none => rw [hf₀ j (by simpa using List.getElem?_eq_none_iff.mp hg)]; rfl
      | some g =>
        have hu' : (F.map use)[j]? = some (use g) := by simp only [List.getElem?_map, hg, Option.map_some]
        cases hug : use g with
        | known i =>
          obtain ⟨hi, _⟩ := use_known hug
          obtain ⟨k₀, hk₀⟩ : ∃ k, K[i]? = some k := ⟨_, List.getElem?_eq_getElem hi⟩
          rw [hfk j i (by rw [hu', hug])]
          exact ren_back (K := [] ++ K₂ ++ s.kinds ++ n') hinv' (((hr i k₀ hk₀).weaken _).weaken _)
        | opn c κ => exact ren_back (K := [] ++ K₂ ++ s.kinds ++ n') hinv' (hf j c κ (by rw [hu', hug])).1
    rw [at_, hDlift, ← hres, hover.eq hd']
    exact ⟨p', hself', hty⟩

end OneML.Principal
