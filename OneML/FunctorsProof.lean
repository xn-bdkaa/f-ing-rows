import OneML.FunctorsOver

/-!
# Principal types with functors as values: the proof

`HasC` and `MatC`: an overlay of typings is a typing, and an overlay of matches is a match. They are carried through one step of the rules
(`has_step`, `mat_step`), and so hold for the least relation closed under them.
-/

namespace OneML.Principal

open Ty

section
variable {I : Type} [Nonempty I] {L : List String} {b₀ : Nat}

variable (L) in
/-- Typing by `Q i` for each member gives a typing of the overlay. -/
def HasC (Q : I → Rel) : Prop :=
  ∀ (e : ExpF) (K : List Kind) (φ : (I → Ty) → Ty) (Γ : I → Den) (Γ' : Den) (b₀ : Nat), e.All L → Valid L φ K b₀ → Over L φ Γ Γ' → (∀ i, (Γ i).WF K) →
    ∀ (ns : I → List Kind) (d : I → Den), (∀ i, (Q i).has e K (Γ i) (ns i) (d i)) →
      ∃ n, (∀ i, ns i = n) ∧ (∀ i, (d i).WF (K ++ n)) ∧
        ∀ φ', Valid L φ' (K ++ n) b₀ → Agree L K φ φ' → ∃ d', Over L φ' d d' ∧ Typing.has e K Γ' n d'

variable (L) in
def MatC (Q : I → Rel) : Prop :=
  ∀ (s : SigF) (K : List Kind) (φ : (I → Ty) → Ty) (Γ : I → Den) (Γ' : Den) (b₀ : Nat), s.All L → s.WF → Valid L φ K b₀ → Over L φ Γ Γ' → (∀ i, (Γ i).WF K) →
    ∀ (a : I → Den) (a' : Den) (own : I → Nat → Ty), Over L φ a a' → (∀ i, (a i).WF K) → (∀ i, (Q i).mat s K (Γ i) (a i) (own i)) →
      (∀ i j k, s.kinds[j]? = some k → (own i j).WF K k) ∧ OwnUni L K s.kinds own ∧ Typing.mat s K Γ' a' (fun j => merge L φ fun i => own i j)

variable {Q : I → Rel} {K : List Kind} {φ : (I → Ty) → Ty} {Γ : I → Den} {Γ' : Den}

/-! ## Names -/

theorem envRel : ∀ {Γ : I → Den} {Γ' : Den}, Over L φ Γ Γ' → (∀ i, (Γ i).WF K) → EnvRel b₀ L K φ (fun i => envOf (Γ i)) (envOf Γ') := by
  intro Γ Γ' h
  induction h with
  | bind d Γ h hd hΓ _ ihΓ =>
    intro hw x
    have hw := fun i => by have := hw i; rw [h i] at this; exact this
    cases x with
    | succ x => have := ihΓ (fun i => (hw i).2) x; simp only [h, envOf, List.getElem?_cons_succ] at this ⊢; exact this
    | zero =>
      simp only [h, envOf, List.getElem?_cons_zero]
      exact .val _ _ _ _ (fun _ => rfl) rfl (fun ms φ' _ hag t ht =>
        ⟨fun i => (Den.view_WF (hw i).1 (ht i)).weaken ms, (hd.agree hag fun i => (hw i).1).view ht⟩) fun ls b hb => by
          obtain ⟨m, c, K₀, e, h₁, h₂⟩ := hd.conV hb
          exact ⟨m, c, e, h₁.scope fun i => by have := Den.conV_WF (hw i).1 (hb i); rw [e i] at this; obtain ⟨_, rfl, h⟩ := this; exact h, h₂⟩
  | sm _ h | mod _ _ h _ | fct _ _ _ _ _ h _ | poly _ _ _ _ h _ _ | nil h | tail _ h | tc _ _ _ h _ | field _ _ _ _ h _ _ => intro _ x; exact .none fun i => by simp [h i, envOf]

/-! ## Signatures -/

theorem SigF.sig_all : ∀ {s : SigF}, s.All L → s.sig.All L
  | .base _, h | .large _ _ _, h => h
  | .func _ _ _ s, h => sig_all (s := s) h.2.2.2
  | .con _ _ s, h => sig_all (s := s) h.2
  | .val _ _ _ s, h => sig_all (s := s) h.2.2

theorem SigF.funLabels_all : ∀ {s : SigF}, s.All L → ∀ l ∈ s.funLabels, l ∈ L
  | .base _, _, _, h | .large _ _ _, _, _, h => by simp [funLabels] at h
  | .func l _ _ s, h, l', h' => by
    rcases List.mem_cons.mp h' with rfl | h'
    · exact h.1
    · exact funLabels_all h.2.2.2 l' h'
  | .con l _ s, h, l', h' => by
    rcases List.mem_cons.mp h' with rfl | h'
    · exact h.1
    · exact funLabels_all h.2 l' h'
  | .val l _ _ s, h, l', h' => by
    rcases List.mem_cons.mp h' with rfl | h'
    · exact h.1
    · exact funLabels_all h.2.2 l' h'

theorem typeFields_look {own : Nat → Ty} {l : String} : ∀ (ts : List String) (n : Nat), l ∉ ts → (Sig.typeFields own ts n .nil).look l = none
  | [], _, _ => rfl
  | l' :: ts, n, h => by
    have hne : l ≠ l' := fun e => h (by rw [e]; exact List.mem_cons_self)
    rw [Sig.typeFields, look_insert_ne hne]; exact typeFields_look ts (n + 1) fun h' => h (List.mem_cons_of_mem _ h')

theorem typeFields_WF {K : List Kind} {own : Nat → Ty} : ∀ (ts : List String) (n : Nat) (ls : List String), ts.Nodup → (∀ l ∈ ts, l ∉ ls) →
    (∀ j, j < ts.length → (own (n + j)).WF K .ty) → (Sig.typeFields own ts n .nil).WF K (.row ls)
  | [], _, _, _, _, _ => trivial
  | l :: ts, n, ls, hn, hl, ho => by
    have hn := List.nodup_cons.mp hn
    refine WF_insert (hl l List.mem_cons_self) (ho 0 (by simp)) (typeFields_WF ts (n + 1) (l :: ls) hn.2 (fun l' h' => ?_) fun j hj => ?_)
    · simp only [List.mem_cons, not_or]; exact ⟨fun e => hn.1 (e ▸ h'), hl l' (List.mem_cons_of_mem _ h')⟩
    · have := ho (j + 1) (by simpa using hj); rwa [show n + (j + 1) = n + 1 + j by omega] at this

theorem types_nodup {s : Sig} (h : s.WF) : s.types.Nodup := (List.nodup_append.mp h).1

theorem kinds_types {s : Sig} {j : Nat} (h : j < s.types.length) : s.kinds[j]? = some .ty := by
  unfold Sig.kinds; rw [List.getElem?_append_left (by simpa using h)]; simp [h]

/-! ### Type constructors of a signature -/

theorem con_WF' {K : List Kind} {j : Nat} {k : Kind} (h : K[j]? = some k) : (Ty.con j).WF K k := by
  cases k with
  | ty | con _ => exact h
  | row ls => exact ⟨ls, h, fun _ h => h⟩

theorem isMod_iff {d : Den} {r : Ty} {b : Den} : d.IsMod r b ↔ d = mkMod r b := by
  cases b <;> simp [Den.IsMod, mkMod]

theorem conKinds_con : ∀ {s : SigF} {i : Nat} {k : Kind}, s.conKinds[i]? = some k → ∃ m, k = .con m
  | .func _ _ _ s, _, _, h => conKinds_con (s := s) h
  | .val _ _ _ s, _, _, h => conKinds_con (s := s) h
  | .con _ m s, 0, _, h => by simp [SigF.conKinds] at h; exact ⟨m, h.symm⟩
  | .con _ _ s, i + 1, _, h => conKinds_con (s := s) (i := i) (by simpa [SigF.conKinds] using h)
  | .base _, _, _, h | .large _ _ _, _, _, h => by simp [SigF.conKinds] at h

theorem kinds_con {s : SigF} {i : Nat} {k : Kind} (h : s.conKinds[i]? = some k) : s.kinds[s.sig.kinds.length + i]? = some k := by
  unfold SigF.kinds; rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, h]

/-- From the constructors of a signature to those after the first one -/
theorem con_next {l : String} {m₀ : Nat} {s : SigF} {n : Nat} {P : Nat → Nat → Prop} (h : ∀ i m, (SigF.con l m₀ s).conKinds[i]? = some (.con m) → P m (n + i)) :
    P m₀ n ∧ ∀ i m, s.conKinds[i]? = some (.con m) → P m (n + 1 + i) :=
  ⟨h 0 m₀ (by simp [SigF.conKinds]), fun i m hm => by have := h (i + 1) m (by simpa [SigF.conKinds] using hm); rwa [show n + (i + 1) = n + 1 + i by omega] at this⟩

theorem kinds_small {s : SigF} {j : Nat} {k : Kind} (h : s.sig.kinds[j]? = some k) : s.kinds[j]? = some k := by
  unfold SigF.kinds; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

theorem sig_not_con {s : Sig} {j m : Nat} : s.kinds[j]? ≠ some (.con m) := fun h => by
  rcases List.mem_append.mp (List.mem_of_getElem? h) with h | h
  · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
  · split at h <;> simp at h

/-- An abstract type of a signature is one of the small ones, or a constructor. -/
theorem kinds_cases {s : SigF} {j : Nat} {k : Kind} (h : s.kinds[j]? = some k) :
    s.sig.kinds[j]? = some k ∨ ∃ i m, s.conKinds[i]? = some (.con m) ∧ j = s.sig.kinds.length + i ∧ k = .con m := by
  unfold SigF.kinds at h
  by_cases hj : j < s.sig.kinds.length
  · rw [List.getElem?_append_left hj] at h; exact .inl h
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at h
    obtain ⟨m, rfl⟩ := conKinds_con h
    exact .inr ⟨j - s.sig.kinds.length, m, h, by omega, rfl⟩

/-- What a constructor of a signature may stand for, seen by a family -/
def ConFam (L : List String) (K : List Kind) (m : Nat) (f : I → Ty) : Prop :=
  (∃ c, K[c]? = some (.con m) ∧ ∀ i, f i = .con c) ∨ ∃ b, (∀ i, f i = .lam m (b i)) ∧ Uni L K (some m) b .ty

theorem idsFrom_labIn {L : List String} (m : Nat) : ∀ n i : Nat, (idsFrom m i n).LabIn L
  | 0, _ => trivial
  | n + 1, i => ⟨trivial, idsFrom_labIn m n (i + 1)⟩

theorem merge_ids (φ : (I → Ty) → Ty) (m : Nat) : ∀ n i : Nat, merge L φ (fun _ => idsFrom m i n) = idsFrom m i n
  | 0, i => merge_atom φ (c := .bv m i) trivial
  | n + 1, i => by simp only [idsFrom]; rw [merge_arr φ (fun _ => .bv m i) (fun _ => idsFrom m (i + 1) n), merge_atom φ (c := .bv m i) trivial, merge_ids φ m n (i + 1)]

theorem ConFam.body {m : Nat} {f : I → Ty} (h : ConFam L K m f) (φ : (I → Ty) → Ty) :
    Uni L K (some m) (fun i => (f i).body m) .ty ∧ merge L φ (fun i => (f i).body m) = (merge L φ f).body m := by
  rcases h with ⟨c, hc, h⟩ | ⟨b, h, hu⟩
  · obtain rfl : f = fun _ => .con c := funext h
    refine ⟨.app c (fun _ => ids m) (fun _ => ⟨m, hc, ids_shape m⟩) (Uni.const trivial (ids_WF m) (idsFrom_labIn m m 0)), ?_⟩
    show merge L φ (fun _ => .app c (ids m)) = _
    rw [merge_app φ c (fun _ => ids m), show merge L φ (fun _ : I => ids m) = ids m from merge_ids φ m m 0, merge_atom φ (c := .con c) trivial]; rfl
  · obtain rfl : f = fun i => .lam m (b i) := funext h
    exact ⟨hu, by rw [merge_lam]; rfl⟩

theorem consOf_over {φ : (I → Ty) → Ty} {own : I → Nat → Ty} : ∀ {s : SigF} {n : Nat}, s.All L → (∀ j m, s.conKinds[j]? = some (.con m) → ConFam L K m fun i => own i (n + j)) →
    Over L φ (fun i => s.consOf (own i) n) (s.consOf (fun j => merge L φ fun i => own i j) n)
  | .base _, _, _, _ | .large _ _ _, _, _, _ => .nil fun _ => rfl
  | .func _ _ _ s, n, hs, h => consOf_over (s := s) hs.2.2.2 h
  | .val _ _ _ s, n, hs, h => consOf_over (s := s) hs.2.2 h
  | .con l m s, n, hs, h => by
    obtain ⟨h₀, h⟩ := con_next (P := fun m j => ConFam L K m fun i => own i j) h
    obtain ⟨h₁, h₂⟩ := h₀.body φ
    have ih := consOf_over (φ := φ) (s := s) (n := n + 1) hs.2 h
    refine .field l _ _ hs.1 (fun _ => rfl) ?_ ih
    rw [show (merge L φ fun i => own i n).body m = merge L φ fun i => (own i n).body m from h₂.symm]
    exact .tc _ _ K (fun _ => rfl) h₁

theorem funs_over {φ : (I → Ty) → Ty} {Γ : I → Den} {Γ' : Den} (h : Over L φ Γ Γ') {β : I → Den} {β' : Den} (hβ : Over L φ β β') {own : I → Nat → Ty} : ∀ {s : SigF} {n : Nat}, s.All L →
    (∀ j m, s.conKinds[j]? = some (.con m) → ConFam L K m fun i => own i (n + j)) → Over L φ (fun i => s.funs (own i) (Γ i) (β i) n) (s.funs (fun j => merge L φ fun i => own i j) Γ' β' n)
  | .base _, _, _, _ => .nil fun _ => rfl
  | .large _ _ _, _, _, _ => hβ
  | .func l a b s, n, hs, hc => .field l (fun i => .fct a (.any b) (Γ i)) _ hs.1 (fun _ => rfl) (.fct a (.any b) Γ hs.2.1 hs.2.2.1 (fun _ => rfl) h) (funs_over h hβ hs.2.2.2 hc)
  | .val l m w s, n, hs, hc => .field l (fun i => .poly (.anyV m w) (Γ i) .nil) _ hs.1 (fun _ => rfl) (.poly (.anyV m w) Γ (fun _ => .nil) hs.2.1 (fun _ => rfl) h (.nil fun _ => rfl)) (funs_over h hβ hs.2.2 hc)
  | .con l m s, n, hs, hc => by
    obtain ⟨h₀, hc⟩ := con_next (P := fun m j => ConFam L K m fun i => own i j) hc
    obtain ⟨h₁, h₂⟩ := h₀.body φ
    have ih := funs_over (φ := φ) h hβ (s := s) (n := n + 1) hs.2 hc
    refine .field l _ _ hs.1 (fun _ => rfl) ?_ ih
    rw [show (merge L φ fun i => own i n).body m = merge L φ fun i => (own i n).body m from h₂.symm]
    exact .tc _ _ K (fun _ => rfl) h₁

theorem SigF.consOf_labels {own : Nat → Ty} : ∀ {s : SigF} {n : Nat}, (∀ l ∈ (s.consOf own n).labels, l ∈ s.funLabels) ∧ (s.funLabels.Nodup → (s.consOf own n).labels.Nodup)
  | .base _, _ | .large _ _ _, _ => ⟨fun _ h => h, fun h => h⟩
  | .func _ _ _ s, n | .val _ _ _ s, n => ⟨fun l h => List.mem_cons_of_mem _ ((consOf_labels (s := s) (n := n)).1 l h), fun h => (consOf_labels (s := s) (n := n)).2 (List.nodup_cons.mp h).2⟩
  | .con l _ s, n => by
    have ih := consOf_labels (own := own) (s := s) (n := n + 1)
    exact ⟨fun l' h => (List.mem_cons.mp h).elim (fun e => e ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (ih.1 l' h),
      fun h => List.nodup_cons.mpr ⟨fun h' => (List.nodup_cons.mp h).1 (ih.1 _ h'), ih.2 (List.nodup_cons.mp h).2⟩⟩

theorem consOf_WF {own : Nat → Ty} : ∀ {s : SigF} {n : Nat}, s.funLabels.Nodup → (∀ j m, s.conKinds[j]? = some (.con m) → (own (n + j)).WF K (.con m)) → (s.consOf own n).WF K
  | .base _, _, _, _ | .large _ _ _, _, _, _ => trivial
  | .func _ _ _ s, n, hn, h | .val _ _ _ s, n, hn, h => consOf_WF (s := s) (List.nodup_cons.mp hn).2 h
  | .con l m s, n, hn, h => by
      obtain ⟨h₀, h⟩ := con_next (P := fun m j => (own j).WF K (.con m)) h
      exact ⟨fun h' => (List.nodup_cons.mp hn).1 (SigF.consOf_labels.1 _ h'), body_WF h₀, consOf_WF (s := s) (List.nodup_cons.mp hn).2 h⟩

theorem typesOf_WF {s : SigF} (hs : s.WF) {own : Nat → Ty} (ho : ∀ j k, s.kinds[j]? = some k → (own j).WF K k) : (typesOf s own).WF K := by
  refine (Den.IsMod.wf (isMod_iff.mpr rfl)).mpr ⟨typeFields_WF s.sig.types 0 _ (types_nodup hs.1) (fun l hl h => ?_) fun j hj => ?_, consOf_WF hs.2.1 fun _ _ hm => ho _ _ (kinds_con hm)⟩
  · exact hs.2.2.1 l (SigF.consOf_labels.1 _ h) (List.mem_append_left _ hl)
  · rw [Nat.zero_add]; exact ho _ _ (kinds_small (kinds_types hj))

theorem typesOf_over {φ : (I → Ty) → Ty} {s : SigF} (hs : s.WF) (hL : s.All L) {own : I → Nat → Ty} (ho : ∀ i j k, s.kinds[j]? = some k → (own i j).WF K k)
    (hc : ∀ j m, s.kinds[j]? = some (.con m) → ConFam L K m fun i => own i j) :
    Over L φ (fun i => typesOf s (own i)) (typesOf s fun j => merge L φ fun i => own i j) := by
  have := (typeFields_merge (φ := φ) (own := own) (K := K) s.sig.types 0 (r := fun _ => .nil) (ls := []) (SigF.sig_all hL).1
    fun i => typeFields_WF s.sig.types 0 [] (types_nodup hs.1) (by simp) fun j hj => by rw [Nat.zero_add]; exact ho i j _ (kinds_small (kinds_types hj))).1
  rw [merge_atom φ (c := .nil) trivial] at this
  obtain ⟨d, h₁, h₂⟩ := (consOf_over (φ := φ) (K := K) (own := own) (s := s) (n := s.sig.kinds.length) hL fun _ _ hm => hc _ _ (kinds_con hm)).mk (f := fun i => typesOf s (own i))
    (r := fun i => Sig.typeFields (own i) s.sig.types 0 .nil) fun i => isMod_iff.mpr rfl
  rw [this] at h₂
  rw [isMod_iff.mp h₂] at h₁; exact h₁

/-- Parameters of a signature overlay to a parameter of the signature. -/
theorem selfC {s : SigF} (hs : s.All L) (hs' : s.WF) (hv : Valid L φ K b₀) (hΓ : Over L φ Γ Γ') (hw : ∀ i, (Γ i).WF K) {φ' : (I → Ty) → Ty}
    (hv' : Valid L φ' (K ++ s.kinds) b₀) (hag : Agree L K φ φ') {β : I → Den} {β' : Den} (hβ : Over L φ β β') (hwβ : ∀ i, (β i).WF K) {p : I → Den}
    (hp : ∀ i, SelfF s K (Γ i) (p i) (β i)) : ∃ p', Over L φ' p p' ∧ SelfF s K Γ' p' β' := by
  obtain ⟨r, hr⟩ := ch hp
  have hwr : ∀ i, (Ty.rcd (r i)).WF (K ++ s.kinds) .ty := fun i => ((hr i).2.1.wf.mp (hr i).2.2).1.mono_row (by simp)
  have h₁ := Self_merge (envRel hΓ hw) hv (ps := s.kinds) hv' hag (SigF.sig_all hs) hwr fun i => (hr i).1
  have hk : ∀ j k, s.kinds[j]? = some k → (K ++ s.kinds)[K.length + j]? = some k := fun j k hj => by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hj
  have hc : ∀ j m, s.kinds[j]? = some (.con m) → ConFam L (K ++ s.kinds) m fun _ : I => Ty.con (K.length + j) := fun j _ hj => .inl ⟨_, hk j _ hj, fun _ => rfl⟩
  have eo : (fun j => merge L φ' fun _ : I => Ty.con (K.length + j)) = fun j => .con (K.length + j) := funext fun j => merge_atom φ' trivial
  have ht := typesOf_over (φ := φ') hs' hs (own := fun (_ : I) j => .con (K.length + j)) (K := K ++ s.kinds) (fun _ j k hj => con_WF' (hk j k hj)) hc
  rw [eo] at ht
  have hΓ₁ : Over L φ' (fun i => .bind (typesOf s fun j => .con (K.length + j)) (Γ i)) (.bind (typesOf s fun j => .con (K.length + j)) Γ') :=
    .bind _ _ (fun _ => rfl) ht (hΓ.agree hag hw)
  have hf := funs_over (K := K ++ s.kinds) hΓ₁ (hβ.agree hag hwβ) (own := fun (_ : I) j => .con (K.length + j)) (n := s.sig.kinds.length) hs fun _ _ hm => hc _ _ (kinds_con hm)
  rw [eo] at hf
  obtain ⟨p', h₂, h₃⟩ := hf.mk fun i => (hr i).2.1
  rw [merge_rcd] at h₁
  exact ⟨p', h₂, _, h₁, h₃, h₂.wf hv' fun i => (hr i).2.2⟩

/-! ## Calls -/

/-- Calls of functors overlay to a call. -/
theorem callC (hQ : HasC L Q) (hM : MatC L Q) (hv : Valid L φ K b₀) {F a : I → Den} {F' a' : Den} (hF : Over L φ F F') (hwF : ∀ i, (F i).WF K)
    (ha : Over L φ a a') (hwa : ∀ i, (a i).WF K) {ns : I → List Kind} {t : I → Den} (h : ∀ i, Call (Q i) (F i) K (a i) (ns i) (t i)) :
    ∃ n, (∀ i, ns i = n) ∧ (∀ i, (t i).WF (K ++ n)) ∧
      ∀ φ', Valid L φ' (K ++ n) b₀ → Agree L K φ φ' → ∃ t', Over L φ' t t' ∧ Call Typing F' K a' n t' := by
  cases hF with
  | fct s e Γ hs he hF hΓ =>
    have hwF := fun i => by have := hwF i; rw [hF i] at this; exact this
    have hs' := (hwF pick).1
    have hwΓ := fun i => (hwF i).2
    -- the large fields in the rest have the same labels
    have hβ := ha.bigOf.others s
    have hwβ : ∀ i, (s.others (a i).bigOf).WF K := fun i => SigF.others_WF (bigOf_WF (hwa i))
    have hok : s.Ok a'.bigOf := by
      obtain ⟨_, _, _, h₁, h₂, _⟩ := h pick
      rw [hF pick] at h₁; obtain ⟨rfl, _, _⟩ := Den.fct.inj h₁
      unfold SigF.Ok at h₂ ⊢; rwa [hβ.labels.1 pick] at h₂
    have eat : ∀ i, s.at (a i).bigOf = s.at a'.bigOf := fun i => by unfold SigF.at; rw [hβ.labels.1 i]
    let s₀ := s
    have hs₀ := hs
    generalize hs₁ : s.at a'.bigOf = s₁ at eat
    have this : ∀ i, ∃ q : (Nat → Ty) × Den × Den, (Q i).mat s₁ K (Γ i) (a i) q.1 ∧ SelfF s₁ K (Γ i) q.2.1 (s.others (a i).bigOf) ∧
        (Q i).has e (K ++ s₁.kinds) (.bind q.2.1 (Γ i)) (ns i) q.2.2 ∧ t i = q.2.2.subst (fill K.length s₁.kinds.length q.1) := fun i => by
      obtain ⟨s₂, e₂, Γ₂, h₁, _, own, p, b, h₂⟩ := h i
      rw [hF i] at h₁; obtain ⟨rfl, rfl, h₅⟩ := Den.fct.inj h₁; rw [← h₅, eat i] at h₂
      exact ⟨(own, p, b), h₂⟩
    have hs : s₁.All L := by rw [← hs₁]; exact SigF.wide_All hβ.labels.2 hs₀
    have hs' : s₁.WF := by rw [← hs₁]; exact SigF.wide_WF hs'
    obtain ⟨q, hq⟩ := ch this
    obtain ⟨ho, hou, hmat⟩ := hM s₁ K φ Γ _ _ hs hs' hv hΓ hwΓ a a' (fun i => (q i).1) ha hwa fun i => (hq i).1
    have hwp : ∀ i, (Den.bind (q i).2.1 (Γ i)).WF (K ++ s₁.kinds) := fun i => ⟨(hq i).2.1.choose_spec.2.2, (hwΓ i).weaken _⟩
    have body : ∀ {φ₁ : (I → Ty) → Ty}, Valid L φ₁ (K ++ s₁.kinds) b₀ → Agree L K φ φ₁ → ∃ p', SelfF s₁ K _ p' (s.others a'.bigOf) ∧ _ := fun {φ₁} hv₁ hag₁ => by
      obtain ⟨p', h₁, h₂⟩ := selfC hs hs' hv hΓ hwΓ hv₁ hag₁ hβ hwβ fun i => (hq i).2.1
      exact ⟨p', h₂, hQ e (K ++ s₁.kinds) φ₁ _ _ _ he hv₁ (.bind _ _ (fun _ => rfl) h₁ (hΓ.agree hag₁ hwΓ)) hwp ns _ fun i => (hq i).2.2.1⟩
    obtain ⟨φ₁, hv₁, hag₁⟩ := hv.extend s₁.kinds
    obtain ⟨_, _, n, hn, hwb, _⟩ := body hv₁ hag₁
    have et : t = fun i => (q i).2.2.subst (fill K.length s₁.kinds.length (q i).1) := funext fun i => (hq i).2.2.2
    subst et
    refine ⟨n, hn, fun i => Den.subst_WF (fill_WF (ho i)) (hwb i), fun φ' hv' hag => ?_⟩
    have hv₂ := pull_valid (ps := s₁.kinds) hv.base hv' ho
    have hag₂ : Agree L K φ _ := hag.trans (ms := []) (by simpa using pull_agree hv.base hv' ho)
    obtain ⟨p', hp', n', hn', _, hb⟩ := body (hv₂.prefix (by have := hv.base; simp; omega)) hag₂
    have : n' = n := (hn' pick).symm.trans (hn pick)
    subst this
    obtain ⟨b', hb₁, hb₂⟩ := hb _ hv₂ (Agree.refl _ _)
    refine ⟨_, hb₁.subst hv.base hv' ho hou (own' := fun j => merge L φ fun i => (q i).1 j) (fun j hj => ?_) hwb, s, e, _, rfl, hok, by rw [hs₁]; exact ⟨_, p', b', hmat, hp', hb₂, rfl⟩⟩
    have hj' := List.getElem?_eq_getElem hj
    rcases kinds_cases hj' with h | ⟨_, m, _, _, h⟩
    · exact (hag _ _ (kinds_all (SigF.sig_all hs) j _ h) fun i => ho i j _ hj').symm
    · obtain ⟨b, hb, hu⟩ := hou j _ (hj'.trans (congrArg some h))
      show merge L φ (fun i => (q i).1 j) = merge L φ' fun i => (q i).1 j
      simp only [hb, merge_lam, merge_uni_agree hag hu]
  | sm _ h' | tc _ _ _ h' _ | mod _ _ h' _ | poly _ _ _ _ h' _ _ | nil h' | tail _ h' | bind _ _ h' _ _ | field _ _ _ _ h' _ _ =>
    obtain ⟨_, _, _, h, _⟩ := h pick; rw [h' pick] at h; cases h

/-! ## Matching -/

theorem funsC (hQ : HasC L Q) (hM : MatC L Q) (hv : Valid L φ K b₀) (hΓ : Over L φ Γ Γ') (hwΓ : ∀ i, (Γ i).WF K) {big : I → Den} {big' : Den}
    (hb : Over L φ big big') (hwb : ∀ i, (big i).WF K) {m : I → Den} {m' : Den} (hm : Over L φ m m') (hwm : ∀ i, (m i).WF K) {own : I → Nat → Ty} : ∀ {s : SigF} {n : Nat}, s.All L →
    (∀ i, MatFuns (Q i) K (Γ i) (m i) (big i) (own i) s n) → MatFuns Typing K Γ' m' big' (fun j => merge L φ fun i => own i j) s n
  | .base _, _, _, _ | .large _ _ _, _, _, _ => trivial
  | .val l j w s, n, hs, h => by
    refine ⟨?_, funsC hQ hM hv hΓ hwΓ hb hwb hm hwm hs.2.2 fun i => (h i).2⟩
    obtain ⟨t, ht⟩ := ch fun i => (h i).1
    obtain ⟨φ₁, hv₁, hag₁⟩ := hv.extend (List.replicate j .ty)
    obtain ⟨n', _, hwt, h'⟩ := hQ (.low (.dot (.var 0) l)) _ φ₁ _ _ _ ⟨hs.1, trivial⟩ hv₁ (.bind _ _ (fun _ => rfl) (hm.agree hag₁ hwm) (.nil fun _ => rfl))
      (fun i => ⟨(hwm i).weaken _, trivial⟩) _ _ fun i => (ht i).1
    rename_i hn'
    obtain rfl := hn' pick
    simp only [List.append_nil] at hwt h'
    obtain ⟨d', h₁, h₂⟩ := h' φ₁ hv₁ (Agree.refl _ _)
    rw [← (Over.sm t fun _ => rfl).eq h₁] at h₂
    refine ⟨_, h₂, ?_⟩
    have := (Is_here (envRel (b₀ := b₀) (hΓ.agree hag₁ hwΓ) fun i => (hwΓ i).weaken _) hv₁ (own := fun _ => news K.length j) (fun x => ?_) w hs.2.1 (k := .ty) trivial hwt fun i => (ht i).2).2
    · rwa [show (fun x : Nat => merge L φ₁ fun _ : I => news K.length j x) = news K.length j from funext fun x => by unfold news; split <;> exact merge_atom φ₁ trivial] at this
    · unfold news; split
      · next hx => exact .inr (.inr ⟨.ty, trivial, fun _ => con_WF' (k := .ty) (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; simp [hx])⟩)
      · exact .nil fun _ => rfl
  | .con l m s, n, hs, h => by
    refine ⟨?_, funsC hQ hM hv hΓ hwΓ hb hwb hm hwm hs.2 fun i => (h i).2⟩
    obtain ⟨c, hc⟩ := ch fun i => (h i).1
    rcases hb.look l with ⟨h₁, _⟩ | ⟨g, g', h₁, h₂, hg⟩
    · have := (hc pick).1; rw [h₁ pick] at this; cases this
    obtain rfl : g = fun i => .tc m (c i) := funext fun i => Option.some.inj ((h₁ i).symm.trans (hc i).1)
    cases hg with
    | tc m' b K₀ h hu =>
      obtain rfl := (Den.tc.inj (h pick)).1
      obtain rfl : c = b := funext fun i => (Den.tc.inj (h i)).2
      refine ⟨_, h₂, ?_⟩
      show merge L φ (fun i => own i n) = _
      rw [show (fun i => own i n) = fun i => .lam m (c i) from funext fun i => (hc i).2, merge_lam]
    | sm _ h | mod _ _ h _ | fct _ _ _ _ _ h _ | poly _ _ _ _ h _ _ | nil h | tail _ h | bind _ _ h _ _ | field _ _ _ _ h _ _ => have := h pick; cases this
  | .func l a b s, n, hs, h => by
    refine ⟨?_, funsC hQ hM hv hΓ hwΓ hb hwb hm hwm hs.2.2.2 fun i => (h i).2⟩
    have : ∀ i, ∃ q : Den × Den × List Kind × Den × (Nat → Ty), (big i).look l = some q.1 ∧ a.WF ∧ b.WF ∧ SelfF a K (Γ i) q.2.1 ∧
        Call (Q i) q.1 (K ++ a.kinds) q.2.1 q.2.2.1 q.2.2.2.1 ∧ b.Ok q.2.2.2.1.bigOf ∧ (Q i).mat b (K ++ a.kinds ++ q.2.2.1) (.bind q.2.1 (Γ i)) q.2.2.2.1 q.2.2.2.2 := fun i => by
      obtain ⟨F, p, ms, d, own, h⟩ := (h i).1; exact ⟨(F, p, ms, d, own), h⟩
    obtain ⟨q, hq⟩ := ch this
    have ha := (hq pick).2.1
    have hbw := (hq pick).2.2.1
    rcases hb.look l with ⟨h₁, _⟩ | ⟨F, F', h₁, h₂, hF⟩
    · have := (hq pick).1; rw [h₁ pick] at this; cases this
    obtain rfl : F = fun i => (q i).1 := funext fun i => by have := (h₁ i).symm.trans (hq i).1; exact Option.some.inj this
    have hwF := fun i => Den.look_WF (hwb i) (hq i).1
    obtain ⟨φ₁, hv₁, hag₁⟩ := hv.extend a.kinds
    obtain ⟨p', hp, hp'⟩ := selfC hs.2.1 ha hv hΓ hwΓ hv₁ hag₁ (.tail false fun _ => rfl) (fun _ => trivial) fun i => (hq i).2.2.2.1
    have hwp : ∀ i, (q i).2.1.WF (K ++ a.kinds) := fun i => (hq i).2.2.2.1.choose_spec.2.2
    obtain ⟨n, hn, hwd, hc⟩ := callC hQ hM hv₁ (hF.agree hag₁ hwF) (fun i => (hwF i).weaken _) hp hwp fun i => (hq i).2.2.2.2.1
    obtain ⟨φ₂, hv₂, hag₂⟩ := hv₁.extend n
    obtain ⟨d', hd, hd'⟩ := hc φ₂ hv₂ hag₂
    have hΓ₂ : Over L φ₂ (fun i => .bind (q i).2.1 (Γ i)) (.bind p' Γ') :=
      .bind _ _ (fun _ => rfl) (hp.agree hag₂ hwp) ((hΓ.agree hag₁ hwΓ).agree hag₂ fun i => (hwΓ i).weaken _)
    have hm := (hM b (K ++ a.kinds ++ n) φ₂ _ _ _ hs.2.2.1 hbw hv₂ hΓ₂ (fun i => ⟨(hwp i).weaken _, ((hwΓ i).weaken _).weaken _⟩) _ d' (fun i => (q i).2.2.2.2)
      hd hwd fun i => by have := (hq i).2.2.2.2.2.2; rwa [hn i] at this).2.2
    exact ⟨F', p', n, d', _, h₂, ha, hbw, hp', hd', by have := (hq pick).2.2.2.2.2.1; unfold SigF.Ok at this ⊢; rwa [(hd.bigOf.others b).labels.1 pick] at this, hm⟩

/-- What is given for the constructors of a signature -/
theorem conOwn {R : I → Rel} {Γ m₀ : I → Den} {big : I → Den} {big' : Den} (hb : Over L φ big big') (hwb : ∀ i, (big i).WF K) {own : I → Nat → Ty} : ∀ {s : SigF} {n : Nat},
    (∀ i, MatFuns (R i) K (Γ i) (m₀ i) (big i) (own i) s n) → ∀ j m, s.conKinds[j]? = some (.con m) → ∃ b, (∀ i, own i (n + j) = .lam m (b i)) ∧ Uni L K (some m) b .ty
  | .base _, _, _, _, m, hm | .large _ _ _, _, _, _, m, hm => by simp [SigF.conKinds] at hm
  | .func _ _ _ s, n, h, j, m, hm | .val _ _ _ s, n, h, j, m, hm => conOwn hb hwb (s := s) (fun i => (h i).2) j m hm
  | .con l m₀ s, n, h, 0, m, hm => by
    obtain rfl : m₀ = m := by simpa [SigF.conKinds] using hm
    obtain ⟨c, hc⟩ := ch fun i => (h i).1
    refine ⟨c, fun i => (hc i).2, ?_⟩
    rcases hb.look l with ⟨h₁, _⟩ | ⟨g, g', h₁, h₂, hg⟩
    · have := (hc pick).1; rw [h₁ pick] at this; cases this
    obtain rfl : g = fun i => .tc m₀ (c i) := funext fun i => Option.some.inj ((h₁ i).symm.trans (hc i).1)
    cases hg with
    | tc m' b K₀ h hu =>
      obtain rfl := (Den.tc.inj (h pick)).1
      obtain rfl : c = b := funext fun i => (Den.tc.inj (h i)).2
      exact hu.scope fun i => Den.look_WF (hwb i) (hc i).1
    | sm _ h | mod _ _ h _ | fct _ _ _ _ _ h _ | poly _ _ _ _ h _ _ | nil h | tail _ h | bind _ _ h _ _ | field _ _ _ _ h _ _ => have := h pick; cases this
  | .con l _ s, n, h, j + 1, m, hm => by
    rw [show n + (j + 1) = n + 1 + j by omega]
    exact conOwn hb hwb (s := s) (fun i => (h i).2) j m (by simpa [SigF.conKinds] using hm)

/-- Instances of the polymorphic fields of a family of modules overlay. -/
theorem lowC (hQ : HasC L Q) (hv : Valid L φ K b₀) {p : Option String → Bool} {r : I → Ty} {big : I → Den} {big' : Den} (hb : Over L φ big big') : (∀ i, (big i).WF K) →
    ∀ (ls : List String), (∀ l ∈ ls, l ∈ L) → (∀ l ∈ big'.labels, l ∉ ls) → (∀ i, (r i).WF K (.row (big'.labels ++ ls))) → ∀ r₁ : I → Ty, (∀ i, LowAt (Q i) K p (r i) (big i) (r₁ i)) →
      (∀ i, (r₁ i).WF K (.row ls)) ∧ LowAt Typing K p (merge L φ r) big' (merge L φ r₁) := by
  induction hb with
  | nil h =>
    intro _ ls _ _ hr r₁ h₁
    obtain rfl : r₁ = r := funext fun i => by have := h₁ i; rw [h i] at this; exact this
    exact ⟨hr, rfl⟩
  | tail k h =>
    intro _ ls _ _ hr r₁ h₁
    cases k with
    | true =>
      obtain rfl : r₁ = r := funext fun i => by have := h₁ i; rw [h i] at this; exact this
      exact ⟨hr, rfl⟩
    | false =>
      have h₁ := fun i => by have := h₁ i; rw [h i] at this; exact this
      obtain rfl : r₁ = r := funext fun i => (h₁ i).2
      exact ⟨hr, (h₁ pick).1, rfl⟩
  | field l d b hl h hd hb _ ih =>
    intro hw ls hL hls hr r₁ h₁
    have hw := fun i => by have := hw i; rw [h i] at this; exact this
    have h₁ := fun i => by have := h₁ i; rw [h i] at this; unfold LowAt at this; exact this
    have hlb : l ∉ (Den.labels _) := fun h' => (hw pick).1 (by rw [hb.labels.1 pick]; exact h')
    unfold LowAt
    by_cases hp : p (some l)
    · simp only [hp, ite_true] at h₁ ⊢
      have : ∀ i, ∃ q : Ty × Ty, (Q i).has (.low (.var 0)) K (.bind (d i) .nil) [] (.sm q.1) ∧ LowAt (Q i) K p (r i) (b i) q.2 ∧ r₁ i = q.2.insert l q.1 := fun i => by
        obtain ⟨t, r₁, h⟩ := h₁ i; exact ⟨(t, r₁), h⟩
      obtain ⟨q, hq⟩ := ch this
      have hl' : l ∉ ls := hls l (by simp [Den.labels])
      obtain ⟨h₂, h₃⟩ := ih (fun i => (hw i).2.2) (l :: ls) (fun l' h => (List.mem_cons.mp h).elim (· ▸ hl) (hL l')) (fun l' h' h => (List.mem_cons.mp h).elim (fun e => hlb (e ▸ h')) (hls l' (List.mem_cons_of_mem _ h')))
        (fun i => (hr i).mono_row fun l' h => by simp only [Den.labels, List.mem_append, List.mem_cons] at h ⊢; rcases h with h | h | h <;> simp [h]) (fun i => (q i).2) fun i => (hq i).2.1
      obtain ⟨n, hn, hwt, h'⟩ := hQ (.low (.var 0)) K φ (fun i => .bind (d i) .nil) _ _ trivial hv (.bind _ _ (fun _ => rfl) hd (.nil fun _ => rfl)) (fun i => ⟨(hw i).2.1, trivial⟩) _ _ fun i => (hq i).1
      obtain rfl := hn pick
      simp only [List.append_nil] at hwt h'
      obtain ⟨d', h₄, h₅⟩ := h' φ hv (Agree.refl _ _)
      rw [← (Over.sm (fun i => (q i).1) fun _ => rfl).eq h₄] at h₅
      obtain rfl : r₁ = fun i => (q i).2.insert l (q i).1 := funext fun i => (hq i).2.2
      exact ⟨fun i => WF_insert hl' (hwt i) (h₂ i), _, _, h₅, h₃, merge_insert φ hl fun i => look_of_WF (h₂ i) List.mem_cons_self⟩
    · simp only [hp] at h₁ ⊢
      exact ih (fun i => (hw i).2.2) ls hL (fun l' h' => hls l' (List.mem_cons_of_mem _ h')) (fun i => (hr i).mono_row fun l' h => by
        simp only [Den.labels, List.cons_append]; exact List.mem_cons_of_mem _ h) r₁ h₁
  | sm _ h | tc _ _ _ h _ | mod _ _ h _ | fct _ _ _ _ _ h _ | poly _ _ _ _ h _ _ | bind _ _ h _ _ => intro _ _ _ _ _ _ h₁; have := h₁ pick; rw [h pick] at this; exact this.elim

theorem mat_step (hQ : HasC L Q) (hM : MatC L Q) : MatC L fun i => Step (Q i) := by
  intro s K φ Γ Γ' b₀ hs hs' hv hΓ hwΓ a a' own ha hwa h
  have : ∀ i, ∃ q : Ty × Den × Ty, (a i).IsMod q.1 q.2.1 ∧ LowAt (Q i) K s.lows q.1 q.2.1 q.2.2 ∧ s.sig.Match K (envOf (Γ i)) (.rcd q.2.2) (own i) ∧
      MatFuns (Q i) K (.bind (typesOf s (own i)) (Γ i)) (a i) q.2.1 (own i) s s.sig.kinds.length ∧
      ∀ j, s.kinds.length ≤ j → own i j = .nil := fun i => by
    obtain ⟨r, big, r', h⟩ := h i; exact ⟨(r, big, r'), h⟩
  obtain ⟨q, hq⟩ := ch this
  obtain ⟨b', hb, hm⟩ := ha.isMod fun i => (hq i).1
  have hwm := fun i => (hq i).1.wf.mp (hwa i)
  obtain ⟨hwr, hlow⟩ := lowC hQ hv hb (fun i => (hwm i).2) [] (by simp) (by simp) (fun i => by rw [List.append_nil, ← hb.labels.1 i]; exact (hwm i).1) _ fun i => (hq i).2.1
  obtain ⟨h₁, h₂⟩ := Match_merge (envRel hΓ hwΓ) hv (SigF.sig_all hs) hs'.1 (a := fun i => .rcd (q i).2.2) (own := own)
    hwr fun i => (hq i).2.2.1
  have hcon : OwnUni L K s.kinds own := fun j m₀ hj => by
    rcases kinds_cases hj with h | ⟨i₀, m, hm, rfl, e⟩
    · exact absurd h sig_not_con
    · cases e; exact conOwn hb (fun i => (hwm i).2) (fun i => (hq i).2.2.2.1) i₀ m₀ hm
  have ho : ∀ i j k, s.kinds[j]? = some k → (own i j).WF K k := fun i j k hj => by
    rcases kinds_cases hj with h | ⟨_, m, hm, rfl, rfl⟩
    · exact h₁ i j k h
    · obtain ⟨b, hb, hu⟩ := hcon _ _ hj
      rw [hb i]; exact ⟨rfl, hu.wf i⟩
  have hnice : ∀ j, Nice L K fun i => own i j := fun j => by
    cases hj : s.kinds[j]? with
    | none => exact .nil fun i => (hq i).2.2.2.2 j (List.getElem?_eq_none_iff.mp hj)
    | some k =>
      rcases kinds_cases hj with h | ⟨_, m, hm, rfl, rfl⟩
      · exact .inr (.inr ⟨k, kinds_all (SigF.sig_all hs) j k h, fun i => ho i j k hj⟩)
      · exact .inr (.inl ⟨m, hcon _ _ hj⟩)
  have h₂ := h₂ hnice
  rw [merge_rcd] at h₂
  refine ⟨ho, hcon, typing_intro.2 _ _ _ _ _ ⟨_, b', _, hm, hlow, h₂, ?_, fun j hj => ?_⟩⟩
  · exact funsC hQ hM hv (.bind _ _ (fun _ => rfl) (typesOf_over hs' hs ho fun j m hj => .inr (hcon j m hj)) hΓ) (fun i => ⟨typesOf_WF hs' (ho i), hwΓ i⟩)
      hb (fun i => (hwm i).2) ha hwa hs fun i => (hq i).2.2.2.1
  · show merge L φ (fun i => own i j) = .nil
    rw [show (fun i => own i j) = fun _ => .nil from funext fun i => (hq i).2.2.2.2 j hj]; exact merge_atom φ trivial

/-! ## Expressions -/

theorem HasC.pure (hQ : HasC L Q) {e : ExpF} (he : e.All L) (hv : Valid L φ K b₀) (hΓ : Over L φ Γ Γ') (hw : ∀ i, (Γ i).WF K) {ns : I → List Kind} {d : I → Den}
    (h : ∀ i, (Q i).has e K (Γ i) (ns i) (d i)) (hd : ∀ i, (d i).WF K) : ∃ n d', Over L φ d d' ∧ Typing.has e K Γ' n d' := by
  obtain ⟨n, _, _, h'⟩ := hQ e K φ Γ Γ' _ he hv hΓ hw ns d h
  obtain ⟨φ', hv', hag⟩ := hv.extend n
  obtain ⟨d', h₁, h₂⟩ := h' φ' hv' hag
  exact ⟨n, d', h₁.agree (fun f k hk hf => (hag f k hk hf).symm) hd, h₂⟩

theorem nil_caseF {e : ExpF} {ns : I → List Kind} {d : I → Den} (hns : ∀ i, ns i = []) (hw : ∀ i, (d i).WF K)
    (h : ∃ d', Over L φ d d' ∧ (Step Typing).has e K Γ' [] d') :
    ∃ n, (∀ i, ns i = n) ∧ (∀ i, (d i).WF (K ++ n)) ∧ ∀ φ', Valid L φ' (K ++ n) b₀ → Agree L K φ φ' → ∃ d', Over L φ' d d' ∧ Typing.has e K Γ' n d' := by
  obtain ⟨d', h₁, h₂⟩ := h
  exact ⟨[], hns, fun i => (hw i).weaken [], fun φ' _ hag => ⟨d', h₁.agree hag hw, typing_intro.1 _ _ _ _ _ h₂⟩⟩

omit [Nonempty I] in
theorem refT_eq (a : Ty) : refT a = .rcd ((Ty.nil.insert "set" (.arr a (.rcd .nil))).insert "get" (.arr (.rcd .nil) a)) := by
  simp [refT, Ty.insert, show ("get" : String) < "set" by decide]

theorem refT_merge (φ : (I → Ty) → Ty) (h₁ : "get" ∈ L) (h₂ : "set" ∈ L) (a : I → Ty) : merge L φ (fun i => refT (a i)) = refT (merge L φ a) := by
  simp only [refT_eq]
  rw [merge_rcd, merge_insert φ h₁ fun i => by simp [Ty.insert, Ty.look], merge_insert φ h₂ fun i => rfl, merge_arr, merge_arr, merge_rcd, merge_atom φ (c := .nil) trivial]

/-- What a name or a field gives when it is used -/
theorem useC (hQ : HasC L Q) (hv : Valid L φ K b₀) {g : I → Den} {g' : Den} (hg : Over L φ g g') (hwg : ∀ i, (g i).WF K) {d : I → Den}
    (h' : ∀ i, (∃ e Γ₀ a, g i = .poly e Γ₀ a ∧ (Q i).has e K Γ₀ [] (d i)) ∨ ((∀ e Γ₀ a, g i ≠ .poly e Γ₀ a) ∧ d i = g i)) :
    (∀ i, (d i).WF K) ∧ ∃ d', Over L φ d d' ∧ ((∃ e Γ₀ a, g' = .poly e Γ₀ a ∧ Typing.has e K Γ₀ [] d') ∨ ((∀ e Γ₀ a, g' ≠ .poly e Γ₀ a) ∧ d' = g')) := by
  have hg₀ := hg
  have other : (∀ i e Γ₀ a, g i ≠ .poly e Γ₀ a) → d = g := fun hn => funext fun i => by
    rcases h' i with ⟨e, Γ₀, a, h, _⟩ | ⟨_, h⟩
    · exact absurd h (hn i e Γ₀ a)
    · exact h
  cases hg with
  | poly e Γ₀ a₀ he' hp hΓ₀ ha₀ =>
    have h' : ∀ i, (Q i).has e K (Γ₀ i) [] (d i) := fun i => by
      rcases h' i with ⟨e₂, Γ₂, a₂, h, h'⟩ | ⟨h, _⟩
      · rw [hp i] at h; obtain ⟨rfl, h₅, _⟩ := Den.poly.inj h; rwa [h₅]
      · exact absurd (hp i) (h _ _ _)
    have hw₀ : ∀ i, (Γ₀ i).WF K := fun i => by have := hwg i; rw [hp i] at this; exact this.1
    obtain ⟨n, hn, hwd, h₃⟩ := hQ e K φ Γ₀ _ _ he' hv hΓ₀ hw₀ (fun _ => []) d h'
    obtain rfl := hn pick
    simp only [List.append_nil] at hwd h₃
    obtain ⟨d', h₄, h₅⟩ := h₃ φ hv (Agree.refl _ _)
    exact ⟨hwd, d', h₄, .inl ⟨e, _, _, rfl, h₅⟩⟩
  | sm _ h | mod _ _ h _ | fct _ _ _ _ _ h _ | nil h | tail _ h | tc _ _ _ h _ | bind _ _ h _ _ | field _ _ _ _ h _ _ =>
    obtain rfl := other fun i e Γ₀ a h'' => by rw [h i] at h''; cases h''
    exact ⟨hwg, _, hg₀, .inr ⟨fun e Γ₀ a h => (by cases h), rfl⟩⟩

theorem has_step (hQ : HasC L Q) (hM : MatC L Q) : HasC L fun i => Step (Q i) := by
  intro e K φ Γ Γ' b₀ he hv hΓ hw ns d h
  cases e with
  | var x =>
    rcases hΓ.get x with ⟨h₁, _⟩ | ⟨g, g', h₁, h₂, hg⟩
    · obtain ⟨_, _, h, _⟩ := h pick; rw [h₁ pick] at h; cases h
    have hwg := fun i => Den.get_WF (hw i) (h₁ i)
    obtain ⟨hwd, d', h₃, h₄⟩ := useC hQ hv hg hwg fun i => by obtain ⟨_, E, h, h'⟩ := h i; rw [h₁ i] at h; cases h; exact h'
    exact nil_caseF (fun i => (h i).1) hwd ⟨d', h₃, rfl, g', h₂, h₄⟩
  | int => exact nil_caseF (fun i => (h i).1) (fun i => by rw [(h i).2]; trivial) ⟨_, .sm (fun _ => .int) fun i => (h i).2, rfl, by rw [merge_atom φ (c := .int) trivial]⟩
  | bool => exact nil_caseF (fun i => (h i).1) (fun i => by rw [(h i).2]; trivial) ⟨_, .sm (fun _ => .bool) fun i => (h i).2, rfl, by rw [merge_atom φ (c := .bool) trivial]⟩
  | emp =>
    exact nil_caseF (fun i => (h i).1) (fun i => by rw [(h i).2]; trivial)
      ⟨_, .sm (fun _ => .rcd .nil) fun i => (h i).2, rfl, by rw [merge_rcd, merge_atom φ (c := .nil) trivial]⟩
  | lam e =>
    have : ∀ i, ∃ p : Ty × Ty × List Kind, d i = .sm (.arr p.1 p.2.1) ∧ p.1.WF K .ty ∧ (Q i).has e K (.bind (.sm p.1) (Γ i)) p.2.2 (.sm p.2.1) ∧ p.2.1.WF K .ty :=
      fun i => by obtain ⟨_, a, b, ms, h⟩ := h i; exact ⟨(a, b, ms), h⟩
    obtain ⟨p, hp⟩ := ch this
    have hΓ₁ : Over L φ (fun i => .bind (.sm (p i).1) (Γ i)) _ := .bind _ _ (fun _ => rfl) (.sm (fun i => (p i).1) fun _ => rfl) hΓ
    obtain ⟨m, d', h₁, h₂⟩ := hQ.pure (e := e) he hv hΓ₁ (fun i => ⟨(hp i).2.1, hw i⟩) (fun i => (hp i).2.2.1) fun i => (hp i).2.2.2
    rw [← (Over.sm (fun i => (p i).2.1) fun _ => rfl).eq h₁] at h₂
    exact nil_caseF (fun i => (h i).1) (fun i => by rw [(hp i).1]; exact ⟨(hp i).2.1, (hp i).2.2.2⟩)
      ⟨_, .sm _ fun i => (hp i).1, rfl, _, _, m, by rw [merge_arr], hv.ty fun i => (hp i).2.1, h₂, hv.ty fun i => (hp i).2.2.2⟩
  | app f e =>
    have : ∀ i, ∃ p : Den × List Kind × Den × List Kind, (Q i).has f K (Γ i) p.2.1 p.1 ∧ p.1.WF K ∧ (Q i).has e K (Γ i) p.2.2.2 p.2.2.1 ∧ p.2.2.1.WF K ∧
        ((ns i = [] ∧ ∃ a b, d i = .sm b ∧ p.1 = .sm (.arr a b) ∧ p.2.2.1 = .sm a) ∨ Call (Q i) p.1 K p.2.2.1 (ns i) (d i)) := fun i => by
      rcases h i with ⟨h₁, a, b, ms, ms', h₂, h₃, h₄, h₅⟩ | ⟨F, a, ms, ms', h₁, h₂, h₃, h₄, h₅⟩
      · exact ⟨(.sm (.arr a b), ms, .sm a, ms'), h₃, h₄, h₅, h₄.1, .inl ⟨h₁, a, b, h₂, rfl, rfl⟩⟩
      · exact ⟨(F, ms, a, ms'), h₁, h₂, h₃, h₄, .inr h₅⟩
    obtain ⟨p, hp⟩ := ch this
    obtain ⟨m, F', hF, h₁⟩ := hQ.pure he.1 hv hΓ hw (fun i => (hp i).1) fun i => (hp i).2.1
    obtain ⟨m', a', ha, h₂⟩ := hQ.pure he.2 hv hΓ hw (fun i => (hp i).2.2.1) fun i => (hp i).2.2.2.1
    by_cases hs : F'.IsSmall
    · have : ∀ i, ∃ q : Ty × Ty, ns i = [] ∧ d i = .sm q.2 ∧ (p i).1 = .sm (.arr q.1 q.2) ∧ (p i).2.2.1 = .sm q.1 := fun i => by
        rcases (hp i).2.2.2.2 with ⟨h, a, b, h'⟩ | ⟨_, _, _, h, _⟩
        · exact ⟨(a, b), h, h'⟩
        · have := (hF.small_iff i).mpr hs; rw [h] at this; exact this.elim
      obtain ⟨q, hq⟩ := ch this
      rw [← (Over.sm _ fun i => (hq i).2.2.1).eq hF, merge_arr] at h₁
      rw [← (Over.sm _ fun i => (hq i).2.2.2).eq ha] at h₂
      have hwq : ∀ i, (Ty.arr (q i).1 (q i).2).WF K .ty := fun i => by have := (hp i).2.1; rwa [(hq i).2.2.1] at this
      exact nil_caseF (fun i => (hq i).1) (fun i => by rw [(hq i).2.1]; exact (hwq i).2)
        ⟨_, .sm _ fun i => (hq i).2.1, .inl ⟨rfl, _, _, m, m', rfl, h₁, ⟨hv.ty fun i => (hwq i).1, hv.ty fun i => (hwq i).2⟩, h₂⟩⟩
    · have hc : ∀ i, Call (Q i) (p i).1 K (p i).2.2.1 (ns i) (d i) := fun i => by
        rcases (hp i).2.2.2.2 with ⟨_, a, b, _, h, _⟩ | h
        · exact absurd ((hF.small_iff i).mp (by rw [h]; trivial)) hs
        · exact h
      obtain ⟨n, hn, hwd, h₃⟩ := callC hQ hM hv hF (fun i => (hp i).2.1) ha (fun i => (hp i).2.2.2.1) hc
      refine ⟨n, hn, hwd, fun φ' hv' hag => ?_⟩
      obtain ⟨d', h₄, h₅⟩ := h₃ φ' hv' hag
      exact ⟨d', h₄, typing_intro.1 _ _ _ _ _ (.inr ⟨F', a', m, m', h₁, hF.wf hv fun i => (hp i).2.1, h₂, ha.wf hv fun i => (hp i).2.2.2.1, h₅⟩)⟩
  | ext e l e' =>
    have : ∀ i, ∃ p : Den × Ty × Den × Den × List Kind × List Kind, (Q i).has e K (Γ i) p.2.2.2.2.1 p.1 ∧ p.1.IsMod p.2.1 p.2.2.1 ∧ p.1.WF K ∧
        p.2.1.WF K (.row (l :: p.2.2.1.labels)) ∧ l ∉ p.2.2.1.labels ∧ (Q i).has e' K (Γ i) p.2.2.2.2.2 p.2.2.2.1 ∧ p.2.2.2.1.WF K ∧
        ((∃ t, p.2.2.2.1 = .sm t ∧ (d i).IsMod (p.2.1.insert l t) p.2.2.1) ∨ (¬ p.2.2.2.1.IsSmall ∧ (d i).IsMod p.2.1 (.field l p.2.2.2.1 p.2.2.1))) := fun i => by
      obtain ⟨_, m, r, big, a, ms, ms', h⟩ := h i; exact ⟨(m, r, big, a, ms, ms'), h⟩
    obtain ⟨p, hp⟩ := ch this
    obtain ⟨m, M', hM', h₁⟩ := hQ.pure he.2.1 hv hΓ hw (fun i => (hp i).1) fun i => (hp i).2.2.1
    obtain ⟨m', a', ha, h₂⟩ := hQ.pure he.2.2 hv hΓ hw (fun i => (hp i).2.2.2.2.2.1) fun i => (hp i).2.2.2.2.2.2.1
    obtain ⟨b', hb, hmod⟩ := hM'.isMod fun i => (hp i).2.1
    have hr : ∀ i, (p i).2.1.WF K (.row (l :: b'.labels)) := fun i => by have := (hp i).2.2.2.1; rwa [hb.labels.1 i] at this
    have hl : l ∉ b'.labels := by have := (hp pick).2.2.2.2.1; rwa [hb.labels.1 pick] at this
    have hk : ∀ l' ∈ (Kind.row (l :: b'.labels)).lacks, l' ∈ L := fun l' h' => by
      rcases List.mem_cons.mp h' with rfl | h'
      · exact he.1
      · exact hb.labels.2 l' h'
    have hwb := fun i => ((hp i).2.1.wf.mp (hp i).2.2.1).2
    have common := fun (D : Den) (h : _) =>
      (⟨rfl, M', _, b', a', m, m', h₁, hmod, hM'.wf hv fun i => (hp i).2.2.1, merge_WF hv _ _ hk hr, hl, h₂, ha.wf hv fun i => (hp i).2.2.2.2.2.2.1, h⟩ :
        (Step Typing).has (.ext e l e') K Γ' [] D)
    by_cases hs : a'.IsSmall
    · have : ∀ i, ∃ t, (p i).2.2.2.1 = .sm t ∧ (d i).IsMod ((p i).2.1.insert l t) (p i).2.2.1 := fun i => by
        rcases (hp i).2.2.2.2.2.2.2 with h | ⟨h, _⟩
        · exact h
        · exact absurd ((ha.small_iff i).mpr hs) h
      obtain ⟨t, ht⟩ := ch this
      have hwt : ∀ i, (t i).WF K .ty := fun i => by have := (hp i).2.2.2.2.2.2.1; rwa [(ht i).1] at this
      obtain ⟨D, hD, hD'⟩ := hb.mk fun i => (ht i).2
      rw [merge_insert φ he.1 fun i => look_of_WF (hr i) List.mem_cons_self] at hD'
      refine nil_caseF (fun i => (h i).1) (fun i => (ht i).2.wf.mpr ⟨?_, hwb i⟩) ⟨D, hD, common D (.inl ⟨_, ((Over.sm t fun i => (ht i).1).eq ha).symm, hD'⟩)⟩
      rw [hb.labels.1 i]; exact WF_insert hl (hwt i) (hr i)
    · have : ∀ i, (d i).IsMod (p i).2.1 (.field l (p i).2.2.2.1 (p i).2.2.1) := fun i => by
        rcases (hp i).2.2.2.2.2.2.2 with ⟨t, h, _⟩ | ⟨_, h⟩
        · exact absurd ((ha.small_iff i).mp (by rw [h]; trivial)) hs
        · exact h
      obtain ⟨D, hD, hD'⟩ := (Over.field l _ _ he.1 (fun _ => rfl) ha hb).mk this
      refine nil_caseF (fun i => (h i).1) (fun i => (this i).wf.mpr ⟨(hp i).2.2.2.1, (hp i).2.2.2.2.1, (hp i).2.2.2.2.2.2.1, hwb i⟩) ⟨D, hD, common D (.inr ⟨hs, hD'⟩)⟩
  | drop e l =>
    have : ∀ i, ∃ p : Den × Ty × Den × List Kind, (Q i).has e K (Γ i) p.2.2.2 p.1 ∧ p.1.IsMod p.2.1 p.2.2.1 ∧ p.1.WF K ∧
        ((∃ t r', p.2.1 = r'.insert l t ∧ r'.WF K (.row (l :: p.2.2.1.labels)) ∧ t.WF K .ty ∧ (d i).IsMod r' p.2.2.1) ∨
          ((p.2.2.1.look l).isSome ∧ (d i).IsMod p.2.1 (p.2.2.1.without l))) := fun i => by
      obtain ⟨_, m, r, big, ms, h⟩ := h i; exact ⟨(m, r, big, ms), h⟩
    obtain ⟨p, hp⟩ := ch this
    obtain ⟨m, M', hM', h₁⟩ := hQ.pure he.2 hv hΓ hw (fun i => (hp i).1) fun i => (hp i).2.2.1
    obtain ⟨b', hb, hmod⟩ := hM'.isMod fun i => (hp i).2.1
    have hwm := fun i => (hp i).2.1.wf.mp (hp i).2.2.1
    have hwM := hM'.wf hv fun i => (hp i).2.2.1
    by_cases hl : l ∈ b'.labels
    · have : ∀ i, (d i).IsMod (p i).2.1 ((p i).2.2.1.without l) := fun i => by
        rcases (hp i).2.2.2 with ⟨t, r', h, _⟩ | ⟨_, h⟩
        · have := (hwm i).1; rw [h] at this; exact absurd (by rw [hb.labels.1 i]; exact hl) (WF_of_insert this).1
        · exact h
      obtain ⟨D, hD, hD'⟩ := (hb.without l).mk this
      refine nil_caseF (fun i => (h i).1) (fun i => (this i).wf.mpr ⟨(hwm i).1.mono_row fun _ => Den.without_labels, Den.without_WF (hwm i).2⟩)
        ⟨D, hD, rfl, M', _, b', m, h₁, hmod, hwM, .inr ⟨Den.mem_labels.mpr hl, hD'⟩⟩
    · have : ∀ i, ∃ q : Ty × Ty, (p i).2.1 = q.2.insert l q.1 ∧ q.2.WF K (.row (l :: (p i).2.2.1.labels)) ∧ q.1.WF K .ty ∧ (d i).IsMod q.2 (p i).2.2.1 := fun i => by
        rcases (hp i).2.2.2 with ⟨t, r', h⟩ | ⟨h, _⟩
        · exact ⟨(t, r'), h⟩
        · exact absurd (by have := Den.mem_labels.mp h; rwa [hb.labels.1 i] at this) hl
      obtain ⟨q, hq⟩ := ch this
      have hr : ∀ i, (q i).2.WF K (.row (l :: b'.labels)) := fun i => by have := (hq i).2.1; rwa [hb.labels.1 i] at this
      have hk : ∀ l' ∈ (Kind.row (l :: b'.labels)).lacks, l' ∈ L := fun l' h' => by
        rcases List.mem_cons.mp h' with rfl | h'
        · exact he.1
        · exact hb.labels.2 l' h'
      obtain ⟨D, hD, hD'⟩ := hb.mk fun i => (hq i).2.2.2
      refine nil_caseF (fun i => (h i).1) (fun i => (hq i).2.2.2.wf.mpr ⟨(hq i).2.1.mono_row fun _ => List.mem_cons_of_mem _, (hwm i).2⟩)
        ⟨D, hD, rfl, M', _, b', m, h₁, hmod, hwM, .inl ⟨merge L φ fun i => (q i).1, merge L φ fun i => (q i).2, ?_, merge_WF hv _ _ hk hr, hv.ty fun i => (hq i).2.2.1, hD'⟩⟩
      rw [show (fun i => (p i).2.1) = fun i => (q i).2.insert l (q i).1 from funext fun i => (hq i).1]
      exact merge_insert φ he.1 fun i => look_of_WF (hr i) List.mem_cons_self
  | dot e l =>
    have : ∀ i, ∃ p : Den × Ty × Den × List Kind, (Q i).has e K (Γ i) p.2.2.2 p.1 ∧ p.1.IsMod p.2.1 p.2.2.1 ∧ p.1.WF K ∧
        ((∃ t, p.2.1.look l = some t ∧ d i = .sm t) ∨
          ∃ E, p.2.2.1.look l = some E ∧ ((∃ e Γ₀ a, E = .poly e Γ₀ a ∧ (Q i).has e K Γ₀ [] (d i)) ∨ ((∀ e Γ₀ a, E ≠ .poly e Γ₀ a) ∧ d i = E))) := fun i => by
      obtain ⟨_, m, r, big, ms, h⟩ := h i; exact ⟨(m, r, big, ms), h⟩
    obtain ⟨p, hp⟩ := ch this
    obtain ⟨m, M', hM', h₁⟩ := hQ.pure he.2 hv hΓ hw (fun i => (hp i).1) fun i => (hp i).2.2.1
    obtain ⟨b', hb, hmod⟩ := hM'.isMod fun i => (hp i).2.1
    have hwm := fun i => (hp i).2.1.wf.mp (hp i).2.2.1
    have hwM := hM'.wf hv fun i => (hp i).2.2.1
    rcases hb.look l with ⟨h₂, h₃⟩ | ⟨g, g', h₂, h₃, hg⟩
    · have : ∀ i, ∃ t, (p i).2.1.look l = some t ∧ d i = .sm t := fun i => by
        rcases (hp i).2.2.2 with h | ⟨_, h, _⟩
        · exact h
        · rw [h₂ i] at h; cases h
      obtain ⟨t, ht⟩ := ch this
      have hr : ∀ i, (p i).2.1.WF K (.row b'.labels) := fun i => by have := (hwm i).1; rwa [hb.labels.1 i] at this
      exact nil_caseF (fun i => (h i).1) (fun i => by rw [(ht i).2]; exact (WF_look (hwm i).1 (ht i).1).2.1)
        ⟨_, .sm t fun i => (ht i).2, rfl, M', _, b', m, h₁, hmod, hwM, .inl ⟨_, merge_look_eq hv he.1 hb.labels.2 hr fun i => (ht i).1, rfl⟩⟩
    · obtain ⟨hwd, d', h₄, h₅⟩ := useC hQ hv hg (fun i => Den.look_WF (hwm i).2 (h₂ i)) (d := d) fun i => by
        rcases (hp i).2.2.2 with ⟨t, h, _⟩ | ⟨E, h, h'⟩
        · exact absurd (Den.mem_labels.mp (by rw [h₂ i]; rfl)) (WF_look (hwm i).1 h).1
        · rw [h₂ i] at h; cases h; exact h'
      exact nil_caseF (fun i => (h i).1) hwd ⟨d', h₄, rfl, M', _, b', m, h₁, hmod, hwM, .inr ⟨g', h₃, h₅⟩⟩
  | extP e l e' =>
    have : ∀ i, ∃ p : Den × Ty × Den × Den × List Kind, (Q i).has e K (Γ i) p.2.2.2.2 p.1 ∧ p.1.IsMod p.2.1 p.2.2.1 ∧ p.1.WF K ∧
        p.2.1.WF K (.row (l :: p.2.2.1.labels)) ∧ l ∉ p.2.2.1.labels ∧ (Q i).has e' K (Γ i) [] p.2.2.2.1 ∧
        (d i).IsMod p.2.1 (.field l (.poly e' (Γ i) p.2.2.2.1) p.2.2.1) := fun i => by
      obtain ⟨_, _, m, r, big, a, ms, h⟩ := h i; exact ⟨(m, r, big, a, ms), h⟩
    obtain ⟨p, hp⟩ := ch this
    obtain ⟨m, M', hM', h₁⟩ := hQ.pure he.2.1 hv hΓ hw (fun i => (hp i).1) fun i => (hp i).2.2.1
    obtain ⟨n, hn, hwa, h'⟩ := hQ e' K φ Γ Γ' _ he.2.2 hv hΓ hw (fun _ => []) _ fun i => (hp i).2.2.2.2.2.1
    obtain rfl := hn pick
    simp only [List.append_nil] at hwa h'
    obtain ⟨a', ha, h₂⟩ := h' φ hv (Agree.refl _ _)
    obtain ⟨b', hb, hmod⟩ := hM'.isMod fun i => (hp i).2.1
    have hr : ∀ i, (p i).2.1.WF K (.row (l :: b'.labels)) := fun i => by have := (hp i).2.2.2.1; rwa [hb.labels.1 i] at this
    have hl : l ∉ b'.labels := by have := (hp pick).2.2.2.2.1; rwa [hb.labels.1 pick] at this
    have hk : ∀ l' ∈ (Kind.row (l :: b'.labels)).lacks, l' ∈ L := fun l' h' => by
      rcases List.mem_cons.mp h' with rfl | h'
      · exact he.1
      · exact hb.labels.2 l' h'
    have hwb := fun i => ((hp i).2.1.wf.mp (hp i).2.2.1).2
    obtain ⟨D, hD, hD'⟩ := (Over.field l _ _ he.1 (fun _ => rfl) (.poly e' Γ _ he.2.2 (fun _ => rfl) hΓ ha) hb).mk fun i => (hp i).2.2.2.2.2.2
    exact nil_caseF (fun i => (h i).1) (fun i => (hp i).2.2.2.2.2.2.wf.mpr ⟨(hp i).2.2.2.1, (hp i).2.2.2.2.1, ⟨hw i, hwa i⟩, hwb i⟩)
      ⟨D, hD, rfl, (h pick).2.1, M', _, b', a', m, h₁, hmod, hM'.wf hv fun i => (hp i).2.2.1, merge_WF hv _ _ hk hr, hl, h₂, hD'⟩
  | low e =>
    have : ∀ i, ∃ p : Den × List Kind × Ty, (Q i).has e K (Γ i) p.2.1 p.1 ∧ p.1.WF K ∧ d i = .sm p.2.2 ∧
        (p.1 = .sm p.2.2 ∨ ∃ r big r', p.1 = .mod r big ∧ LowAt (Q i) K (fun _ => true) r big r' ∧ p.2.2 = .rcd r') := fun i => by
      obtain ⟨_, m, ms, t, h⟩ := h i; exact ⟨(m, ms, t), h⟩
    obtain ⟨p, hp⟩ := ch this
    obtain ⟨m, M', hM', h₁⟩ := hQ.pure (e := e) he hv hΓ hw (fun i => (hp i).1) fun i => (hp i).2.1
    have hwM := hM'.wf hv fun i => (hp i).2.1
    by_cases hs : M'.IsSmall
    · have e₁ : ∀ i, (p i).1 = .sm (p i).2.2 := fun i => by
        rcases (hp i).2.2.2 with h | ⟨_, _, _, h, _⟩
        · exact h
        · have := (hM'.small_iff i).mpr hs; rw [h] at this; exact this.elim
      have e₂ := (Over.sm _ e₁).eq hM'
      exact nil_caseF (fun i => (h i).1) (fun i => by rw [(hp i).2.2.1, ← e₁ i]; exact (hp i).2.1) ⟨_, .sm _ fun i => (hp i).2.2.1, rfl, M', m, _, h₁, hwM, rfl, .inl e₂.symm⟩
    · have : ∀ i, ∃ q : Ty × Den × Ty, (p i).1 = .mod q.1 q.2.1 ∧ LowAt (Q i) K (fun _ => true) q.1 q.2.1 q.2.2 ∧ (p i).2.2 = .rcd q.2.2 := fun i => by
        rcases (hp i).2.2.2 with h | ⟨r, big, r', h⟩
        · exact absurd ((hM'.small_iff i).mp (by rw [h]; trivial)) hs
        · exact ⟨(r, big, r'), h⟩
      obtain ⟨q, hq⟩ := ch this
      have hwq : ∀ i, (Den.mod (q i).1 (q i).2.1).WF K := fun i => by have := (hp i).2.1; rwa [(hq i).1] at this
      cases hM' with
      | mod r₀ b₀ h₀ hb =>
        obtain rfl : r₀ = fun i => (q i).1 := funext fun i => (Den.mod.inj ((h₀ i).symm.trans (hq i).1)).1
        obtain rfl : b₀ = fun i => (q i).2.1 := funext fun i => (Den.mod.inj ((h₀ i).symm.trans (hq i).1)).2
        obtain ⟨hwr, hlow⟩ := lowC hQ hv hb (fun i => (hwq i).2) [] (by simp) (by simp) (fun i => by rw [List.append_nil, ← hb.labels.1 i]; exact (hwq i).1) _ fun i => (hq i).2.1
        exact nil_caseF (fun i => (h i).1) (fun i => by rw [(hp i).2.2.1, (hq i).2.2]; exact hwr i)
          ⟨_, .sm _ fun i => by rw [(hp i).2.2.1, (hq i).2.2], rfl, _, m, _, h₁, hwM, rfl, .inr ⟨_, _, _, rfl, hlow, merge_rcd _ _⟩⟩
      | sm _ h | tc _ _ _ h _ | fct _ _ _ _ _ h _ | poly _ _ _ _ h _ _ | nil h | tail _ h | bind _ _ h _ _ | field _ _ _ _ h _ _ => have := (h pick).symm.trans (hq pick).1; cases this
  | anyV n w =>
    have : ∀ i, ∃ p : (Nat → Ty) × Ty, (∀ j, j < n → (p.1 j).WF K .ty) ∧ (∀ j, n ≤ j → p.1 j = .nil) ∧ d i = .sm p.2 ∧ w.Is K (envOf (Γ i)) p.1 p.2 ∧ p.2.WF K .ty := fun i => by
      obtain ⟨_, us, t, h⟩ := h i; exact ⟨(us, t), h⟩
    obtain ⟨p, hp⟩ := ch this
    have hwt := fun i => (hp i).2.2.2.2
    have := (Is_here (envRel (b₀ := b₀) hΓ hw) hv (own := fun i => (p i).1) (fun j => by
      by_cases hj : j < n
      · exact .inr (.inr ⟨.ty, trivial, fun i => (hp i).1 j hj⟩)
      · exact .nil fun i => (hp i).2.1 j (Nat.le_of_not_lt hj)) w he (k := .ty) trivial hwt fun i => (hp i).2.2.2.1).2
    exact nil_caseF (fun i => (h i).1) (fun i => by rw [(hp i).2.2.1]; exact hwt i) ⟨_, .sm _ fun i => (hp i).2.2.1, rfl, _, _, fun j hj => hv.ty fun i => (hp i).1 j hj,
      fun j hj => by rw [show (fun i => (p i).1 j) = fun _ => .nil from funext fun i => (hp i).2.1 j hj]; exact merge_atom φ trivial, rfl, this, hv.ty hwt⟩
  | typ w =>
    obtain ⟨a, ha⟩ := ch fun i => (h i).2
    have hwa := fun i => (ha i).2.2
    have := (Is_here (envRel (b₀ := b₀) hΓ hw) hv (own := fun _ _ => .nil) (fun _ => .nil fun _ => rfl) w he (k := .ty) trivial hwa fun i => (ha i).2.1).2
    rw [show (fun _ : Nat => merge L φ fun _ : I => Ty.nil) = fun _ => .nil from funext fun _ => merge_atom φ trivial] at this
    exact nil_caseF (fun i => (h i).1) (fun i => by rw [(ha i).1]; exact hwa i) ⟨_, .sm _ fun i => (ha i).1, rfl, _, by rw [merge_typ], this, hv.ty hwa⟩
  | tcon m w =>
    obtain ⟨a, ha⟩ := ch fun i => (h i).2
    have hwa := fun i => (ha i).2.2
    obtain ⟨hu, this⟩ := Is_here (envRel (b₀ := b₀) hΓ hw) hv (own := fun _ _ => .nil) (fun _ => .nil fun _ => rfl) w he (k := .ty) trivial hwa fun i => (ha i).2.1
    rw [show (fun _ : Nat => merge L φ fun _ : I => Ty.nil) = fun _ => .nil from funext fun _ => merge_atom φ trivial] at this
    exact nil_caseF (fun i => (h i).1) (fun i => by rw [(ha i).1]; exact hwa i) ⟨_, .tc m _ K (fun i => (ha i).1) hu, rfl, _, rfl, this, merge_uni hv hu⟩
  | «seal» e s =>
    have : ∀ i, ∃ p : Den × (Nat → Ty) × List Kind, (Q i).has e K (Γ i) p.2.2 p.1 ∧ p.1.WF K ∧ s.Ok p.1.bigOf ∧ (Q i).mat s K (Γ i) p.1 p.2.1 ∧ SelfF s K (Γ i) (d i) := fun i => by
      obtain ⟨_, _, a, own, ms, h⟩ := h i; exact ⟨(a, own, ms), h⟩
    obtain ⟨p, hp⟩ := ch this
    have hs := (h pick).2.1
    obtain ⟨m, a', ha, h₁⟩ := hQ.pure he.1 hv hΓ hw (fun i => (hp i).1) fun i => (hp i).2.1
    obtain ⟨_, _, h₂⟩ := hM s K φ Γ Γ' _ he.2 hs hv hΓ hw _ a' (fun i => (p i).2.1) ha (fun i => (hp i).2.1) fun i => (hp i).2.2.2.1
    refine ⟨s.kinds, fun i => (h i).1, fun i => (hp i).2.2.2.2.choose_spec.2.2, fun φ' hv' hag => ?_⟩
    obtain ⟨d', h₃, h₄⟩ := selfC he.2 hs hv hΓ hw hv' hag (.tail false fun _ => rfl) (fun _ => trivial) fun i => (hp i).2.2.2.2
    exact ⟨d', h₃, typing_intro.1 _ _ _ _ _ ⟨rfl, hs, a', _, m, h₁, ha.wf hv fun i => (hp i).2.1, by have := (hp pick).2.2.1; unfold SigF.Ok at this ⊢; rwa [(ha.bigOf.others s).labels.1 pick] at this, h₂, h₄⟩⟩
  | any s =>
    have hs := (h pick).2.1
    refine ⟨s.kinds, fun i => (h i).1, fun i => (h i).2.2.choose_spec.2.2, fun φ' hv' hag => ?_⟩
    obtain ⟨d', h₃, h₄⟩ := selfC he hs hv hΓ hw hv' hag (.tail false fun _ => rfl) (fun _ => trivial) fun i => (h i).2.2
    exact ⟨d', h₃, typing_intro.1 _ _ _ _ _ ⟨rfl, hs, h₄⟩⟩
  | ref e =>
    have : ∀ i, ∃ p : Ty × List Kind, d i = .sm (refT p.1) ∧ (Q i).has e K (Γ i) p.2 (.sm p.1) ∧ p.1.WF K .ty := fun i => by
      obtain ⟨_, a, ms, h⟩ := h i; exact ⟨(a, ms), h⟩
    obtain ⟨p, hp⟩ := ch this
    obtain ⟨m, d', h₁, h₂⟩ := hQ.pure (e := e) he.2.2 hv hΓ hw (fun i => (hp i).2.1) fun i => (hp i).2.2
    rw [← (Over.sm (fun i => (p i).1) fun _ => rfl).eq h₁] at h₂
    exact nil_caseF (fun i => (h i).1) (fun i => by rw [(hp i).1]; exact refT_WF (hp i).2.2)
      ⟨_, .sm _ fun i => (hp i).1, rfl, _, m, by rw [refT_merge φ he.1 he.2.1], h₂, hv.ty fun i => (hp i).2.2⟩
  | fn s e =>
    have hs := (h pick).2.2.1
    have : ∀ i, ∃ p : Den × List Kind × Den, SelfF s K (Γ i) p.1 ∧ (Q i).has e (K ++ s.kinds) (.bind p.1 (Γ i)) p.2.1 p.2.2 := fun i => by
      obtain ⟨_, _, _, p, ms, b, h⟩ := h i; exact ⟨(p, ms, b), h⟩
    obtain ⟨p, hp⟩ := ch this
    obtain ⟨φ₁, hv₁, hag₁⟩ := hv.extend s.kinds
    obtain ⟨p', h₁, h₂⟩ := selfC he.1 hs hv hΓ hw hv₁ hag₁ (.tail false fun _ => rfl) (fun _ => trivial) fun i => (hp i).1
    obtain ⟨n, _, _, h₃⟩ := hQ e (K ++ s.kinds) φ₁ _ _ _ he.2 hv₁ (.bind _ _ (fun _ => rfl) h₁ (hΓ.agree hag₁ hw))
      (fun i => ⟨(hp i).1.choose_spec.2.2, (hw i).weaken _⟩) _ _ fun i => (hp i).2
    obtain ⟨φ₂, hv₂, hag₂⟩ := hv₁.extend n
    obtain ⟨b', _, h₄⟩ := h₃ φ₂ hv₂ hag₂
    exact nil_caseF (fun i => (h i).1) (fun i => by rw [(h i).2.1]; exact ⟨hs, hw i⟩) ⟨_, .fct s e Γ he.1 he.2 (fun i => (h i).2.1) hΓ, rfl, rfl, hs, p', n, b', h₂, h₄⟩
  | let_ e e' =>
    by_cases hval : e.isValue
    · simp only [Step, hval, ite_true] at h
      obtain ⟨a, ha⟩ := ch h
      obtain ⟨n₀, hn₀, hwa, h₀⟩ := hQ e K φ Γ Γ' _ he.1 hv hΓ hw (fun _ => []) a fun i => (ha i).1
      obtain rfl := hn₀ pick
      simp only [List.append_nil] at hwa h₀
      obtain ⟨a', ha', h₃⟩ := h₀ φ hv (Agree.refl _ _)
      obtain ⟨n, hn, hwd, h'⟩ := hQ e' K φ _ _ _ he.2 hv (.bind _ _ (fun _ => rfl) (.poly e Γ a he.1 (fun _ => rfl) hΓ ha') hΓ)
        (fun i => ⟨⟨hw i, hwa i⟩, hw i⟩) ns d fun i => (ha i).2
      refine ⟨n, hn, hwd, fun φ' hv' hag => ?_⟩
      obtain ⟨d', h₁, h₂⟩ := h' φ' hv' hag
      exact ⟨d', h₁, typing_intro.1 _ _ _ _ _ (by simp only [Step, hval, ite_true]; exact ⟨a', h₃, h₂⟩)⟩
    · have : ∀ i, ∃ p : List Kind × Den × List Kind, ns i = p.1 ++ p.2.2 ∧ (Q i).has e K (Γ i) p.1 p.2.1 ∧ (Q i).has e' (K ++ p.1) (.bind p.2.1 (Γ i)) p.2.2 (d i) := fun i => by
        have := h i; simp only [Step, hval] at this; simp only [Bool.false_eq_true, ite_false] at this
        obtain ⟨ms, a, ns', h⟩ := this; exact ⟨(ms, a, ns'), h⟩
      obtain ⟨p, hp⟩ := ch this
      obtain ⟨m, hm, hwa, h₁⟩ := hQ e K φ Γ Γ' _ he.1 hv hΓ hw _ _ fun i => (hp i).2.1
      have h₂ : ∀ i, (Q i).has e' (K ++ m) (.bind (p i).2.1 (Γ i)) (p i).2.2 (d i) := fun i => by have := (hp i).2.2; rwa [hm i] at this
      have rest : ∀ {φ₁ : (I → Ty) → Ty}, Valid L φ₁ (K ++ m) b₀ → Agree L K φ φ₁ → ∃ a', Typing.has e K Γ' m a' ∧ _ := fun {φ₁} hv₁ hag₁ => by
        obtain ⟨a', h₃, h₄⟩ := h₁ φ₁ hv₁ hag₁
        exact ⟨a', h₄, hQ e' (K ++ m) φ₁ _ _ _ he.2 hv₁ (.bind _ _ (fun _ => rfl) h₃ (hΓ.agree hag₁ hw)) (fun i => ⟨hwa i, (hw i).weaken _⟩) _ d h₂⟩
      obtain ⟨φ₁, hv₁, hag₁⟩ := hv.extend m
      obtain ⟨_, _, n, hn, hwd, _⟩ := rest hv₁ hag₁
      refine ⟨m ++ n, fun i => by rw [(hp i).1, hm i, hn i], fun i => by rw [← List.append_assoc]; exact hwd i, fun φ' hv' hag => ?_⟩
      rw [← List.append_assoc] at hv'
      obtain ⟨a', h₄, n', hn', _, h₅⟩ := rest (hv'.prefix (by have := hv.base; simp; omega)) hag
      have : n' = n := (hn' pick).symm.trans (hn pick)
      subst this
      obtain ⟨d', h₆, h₇⟩ := h₅ φ' hv' (Agree.refl _ _)
      exact ⟨d', h₆, typing_intro.1 _ _ _ _ _ (by simp only [Step, hval]; simp only [Bool.false_eq_true, ite_false]; exact ⟨m, a', n', rfl, h₄, h₇⟩)⟩

end

/-! ## The least relation -/

/-- What is to be shown for one typing: every family of typings with this member overlays. -/
def Good : Rel where
  has e K Γ ns d := Typing.has e K Γ ns d ∧ ∀ (L : List String) (I : Type) [Nonempty I] (i₀ : I) (φ : (I → Ty) → Ty) (Γ₁ : I → Den) (Γ' : Den) (b₀ : Nat),
    e.All L → Valid L φ K b₀ → Over L φ Γ₁ Γ' → (∀ i, (Γ₁ i).WF K) → ∀ (ns₁ : I → List Kind) (d₁ : I → Den), Γ₁ i₀ = Γ → ns₁ i₀ = ns → d₁ i₀ = d →
      (∀ i, Typing.has e K (Γ₁ i) (ns₁ i) (d₁ i)) → ∃ n, (∀ i, ns₁ i = n) ∧ (∀ i, (d₁ i).WF (K ++ n)) ∧
        ∀ φ', Valid L φ' (K ++ n) b₀ → Agree L K φ φ' → ∃ d', Over L φ' d₁ d' ∧ Typing.has e K Γ' n d'
  mat s K Γ a own := Typing.mat s K Γ a own ∧ ∀ (L : List String) (I : Type) [Nonempty I] (i₀ : I) (φ : (I → Ty) → Ty) (Γ₁ : I → Den) (Γ' : Den) (b₀ : Nat),
    s.All L → s.WF → Valid L φ K b₀ → Over L φ Γ₁ Γ' → (∀ i, (Γ₁ i).WF K) → ∀ (a₁ : I → Den) (a' : Den) (own₁ : I → Nat → Ty), Over L φ a₁ a' → (∀ i, (a₁ i).WF K) →
      Γ₁ i₀ = Γ → a₁ i₀ = a → own₁ i₀ = own → (∀ i, Typing.mat s K (Γ₁ i) (a₁ i) (own₁ i)) →
        (∀ i j k, s.kinds[j]? = some k → (own₁ i j).WF K k) ∧ OwnUni L K s.kinds own₁ ∧ Typing.mat s K Γ' a' (fun j => merge L φ fun i => own₁ i j)

theorem good_le : Good.Le Typing := ⟨fun _ _ _ _ _ h => h.1, fun _ _ _ _ _ h => h.1⟩

open Classical in
theorem good_step : (Step Good).Le Good := by
  have key : ∀ (L : List String) (I : Type) [Nonempty I] (i₀ : I), HasC L (fun i => Step (if i = i₀ then Good else Typing)) ∧ MatC L (fun i => Step (if i = i₀ then Good else Typing)) := by
    intro L I _ i₀
    have hle : ∀ i, (if i = i₀ then Good else Typing).Le Typing := fun i => by
      split
      · exact good_le
      · exact ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩
    have hQ : HasC L (fun i => if i = i₀ then Good else Typing) := fun e K φ Γ Γ' b₀ he hv hΓ hw ns d h => by
      have h₀ := h i₀; simp only [ite_true] at h₀
      exact h₀.2 L I i₀ φ Γ Γ' b₀ he hv hΓ hw ns d rfl rfl rfl fun i => (hle i).1 _ _ _ _ _ (h i)
    have hM : MatC L (fun i => if i = i₀ then Good else Typing) := fun s K φ Γ Γ' b₀ hs hs' hv hΓ hw a a' own ha hwa h => by
      have h₀ := h i₀; simp only [ite_true] at h₀
      exact h₀.2 L I i₀ φ Γ Γ' b₀ hs hs' hv hΓ hw a a' own ha hwa rfl rfl rfl fun i => (hle i).2 _ _ _ _ _ (h i)
    exact ⟨has_step hQ hM, mat_step hQ hM⟩
  constructor
  · intro e K Γ ns d h
    refine ⟨typing_intro.1 _ _ _ _ _ ((Step_mono good_le).1 _ _ _ _ _ h), ?_⟩
    intro L I _ i₀ φ Γ₁ Γ' b₀ he hv hΓ hw ns₁ d₁ h₁ h₂ h₃ hall
    refine (key L I i₀).1 e K φ Γ₁ Γ' b₀ he hv hΓ hw ns₁ d₁ fun i => ?_
    by_cases hi : i = i₀
    · subst hi; simp only [ite_true]; rw [h₁, h₂, h₃]; exact h
    · simp only [hi, ite_false]; exact typing_elim.1 _ _ _ _ _ (hall i)
  · intro s K Γ a own h
    refine ⟨typing_intro.2 _ _ _ _ _ ((Step_mono good_le).2 _ _ _ _ _ h), ?_⟩
    intro L I _ i₀ φ Γ₁ Γ' b₀ hs hs' hv hΓ hw a₁ a' own₁ ha hwa h₁ h₂ h₃ hall
    refine (key L I i₀).2 s K φ Γ₁ Γ' b₀ hs hs' hv hΓ hw a₁ a' own₁ ha hwa fun i => ?_
    by_cases hi : i = i₀
    · subst hi; simp only [ite_true]; rw [h₁, h₂, h₃]; exact h
    · simp only [hi, ite_false]; exact typing_elim.2 _ _ _ _ _ (hall i)

/-- **An overlay of typings is a typing.** -/
theorem typing_merges (L : List String) (I : Type) [Nonempty I] : HasC L (fun _ : I => Typing) := fun e K φ Γ Γ' b₀ he hv hΓ hw ns d h =>
  ((typing_le good_step).1 _ _ _ _ _ (h pick)).2 L I pick φ Γ Γ' b₀ he hv hΓ hw ns d rfl rfl rfl h

/-! ## The scheme -/

def SigF.collect : SigF → List String
  | .base s => s.collect
  | .large ts w ls => (⟨ts, w, some ls⟩ : Sig).collect
  | .func l a b s => l :: (a.collect ++ (b.collect ++ s.collect))
  | .con l _ s => l :: s.collect
  | .val l _ w s => l :: (w.collect ++ s.collect)

def ExpF.collect : ExpF → List String
  | .lam e => e.collect
  | .app f e => f.collect ++ e.collect
  | .ext e l e' | .extP e l e' => l :: (e.collect ++ e'.collect)
  | .drop e l | .dot e l => l :: e.collect
  | .typ w | .tcon _ w | .anyV _ w => w.collect
  | .low e => e.collect
  | .seal e s => e.collect ++ s.collect
  | .let_ e e' => e.collect ++ e'.collect
  | .fn s e => s.collect ++ e.collect
  | .any s => s.collect
  | .ref e => "get" :: "set" :: e.collect
  | _ => []

theorem SigF.all_of {L : List String} : ∀ {s : SigF}, (∀ l ∈ s.collect, l ∈ L) → s.All L
  | .base _, h | .large _ _ _, h => Sig.all_of h
  | .con _ _ _, h => ⟨h _ List.mem_cons_self, all_of fun l hl => h l (List.mem_cons_of_mem _ hl)⟩
  | .val _ _ _ _, h => ⟨h _ List.mem_cons_self, WTy.all_of fun l hl => h l (List.mem_cons_of_mem _ (List.mem_append_left _ hl)), all_of fun l hl => h l (List.mem_cons_of_mem _ (List.mem_append_right _ hl))⟩
  | .func _ _ _ _, h => ⟨h _ List.mem_cons_self, all_of fun l hl => h l (List.mem_cons_of_mem _ (List.mem_append_left _ hl)),
      all_of fun l hl => h l (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hl))),
      all_of fun l hl => h l (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hl)))⟩

theorem ExpF.all_of {L : List String} : ∀ {e : ExpF}, (∀ l ∈ e.collect, l ∈ L) → e.All L
  | .lam e, h => all_of (e := e) h
  | .app _ _, h => ⟨all_of fun l hl => h l (List.mem_append_left _ hl), all_of fun l hl => h l (List.mem_append_right _ hl)⟩
  | .ext _ l _, h | .extP _ l _, h => ⟨h l List.mem_cons_self, all_of fun l' hl => h l' (List.mem_cons_of_mem _ (List.mem_append_left _ hl)),
      all_of fun l' hl => h l' (List.mem_cons_of_mem _ (List.mem_append_right _ hl))⟩
  | .drop _ l, h | .dot _ l, h => ⟨h l List.mem_cons_self, all_of fun l' hl => h l' (List.mem_cons_of_mem _ hl)⟩
  | .typ _, h | .tcon _ _, h | .anyV _ _, h => WTy.all_of h
  | .low e, h => all_of (e := e) h
  | .seal _ _, h => ⟨all_of fun l hl => h l (List.mem_append_left _ hl), SigF.all_of fun l hl => h l (List.mem_append_right _ hl)⟩
  | .let_ _ _, h => ⟨all_of fun l hl => h l (List.mem_append_left _ hl), all_of fun l hl => h l (List.mem_append_right _ hl)⟩
  | .fn _ _, h => ⟨SigF.all_of fun l hl => h l (List.mem_append_left _ hl), all_of fun l hl => h l (List.mem_append_right _ hl)⟩
  | .any _, h => SigF.all_of h
  | .ref _, h => ⟨h _ (by simp [collect]), h _ (by simp [collect]), all_of fun l hl => h l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))⟩
  | .var _, _ | .int, _ | .bool, _ | .emp, _ => trivial

open Classical in
/-- **Principal types, with functors as values.** -/
theorem principalTypesF : PrincipalTypesF := by
  rintro e ⟨ns₀, d₀, h₀⟩
  let I := { p : List Kind × Den // HasDen e [] .nil p.1 p.2 }
  haveI : Nonempty I := ⟨⟨(ns₀, d₀), h₀⟩⟩
  let L := e.collect
  have hL : e.All L := ExpF.all_of fun _ h => h
  have hv₀ : ∀ K, Valid L (fun f : I → Ty => f pick) K := fun K => ⟨by simp, fun f k _ h => h pick, fun f n _ h => h pick⟩
  have H := fun (φ : (I → Ty) → Ty) (hv : Valid L φ []) =>
    typing_merges L I e [] φ (fun _ => .nil) .nil 0 hL hv (.nil fun _ => rfl) (fun _ => trivial) (fun i => i.1.1) (fun i => i.1.2) fun i => i.2
  obtain ⟨n, hn, hw, h₁⟩ := H _ (hv₀ _)
  simp only [List.nil_append] at hw h₁
  obtain ⟨D₀, hD₀, _⟩ := h₁ _ (hv₀ _) (Agree.refl _ _)
  obtain ⟨F, hF, hfill⟩ := hD₀.questions hw
  -- the scope and kind of each question
  have hc : ∀ g : I → Ty, ∃ p : Nat × Kind, g ∈ F → (∀ i, (g i).WF n p.2 ∧ (g i).Below p.1) ∧
      (∀ m, (∀ i, (g i).Below m) → p.1 ≤ m) ∧ ∀ (k : Kind), k.In L → (∀ i, (g i).WF n k) → ∀ (K' : List Kind) (t : Ty), t.WF K' p.2 → t.WF K' k := fun g => by
    by_cases hg : g ∈ F
    · obtain ⟨p, hp⟩ := common (L := L) g (hF g hg); exact ⟨p, fun _ => hp⟩
    · exact ⟨(0, .ty), fun h => absurd h hg⟩
  let q : (I → Ty) → Nat × Kind := fun g => (hc g).choose
  have hq := fun g => (hc g).choose_spec
  have hj : ∀ g : I → Ty, ∃ j, g ∈ F → F[j]? = some g := fun g => by
    by_cases hg : g ∈ F
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hg; exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => absurd h hg⟩
  let u : (I → Ty) → Ty := fun g => .unk (hj g).choose
  have hu : ∀ g, ∃ j, u g = .unk j := fun g => ⟨_, rfl⟩
  obtain ⟨D, hD⟩ := hD₀.change u
  refine ⟨⟨n, F.map q, D⟩, fun ns d => ⟨fun h => ?_, ?_⟩⟩
  · let i : I := ⟨(ns, d), h⟩
    refine ⟨hn i, fun j => match F[j]? with | some g => g i | none => .nil, fun j m k hjk => ?_, ?_⟩
    · obtain rfl : ns = n := hn i
      rw [List.getElem?_map] at hjk
      cases hg : F[j]? with
      | none => rw [hg] at hjk; cases hjk
      | some g =>
        rw [hg] at hjk; simp only [Option.map_some, Option.some.injEq] at hjk
        have := (hq g (List.mem_of_getElem? hg)).1 i
        rw [show (hc g).choose = (m, k) from hjk] at this
        show (match F[j]? with | some g => g i | none => Ty.nil).WF ns k ∧ (match F[j]? with | some g => g i | none => Ty.nil).Below m
        rw [hg]; exact this
    · refine (Over.proj i (hfill u _ (fun f => f i) hu (fun g hg => ?_) D hD) hw).symm
      show (match F[(hj g).choose]? with | some g => g i | none => .nil) = g i
      rw [(hj g).choose_spec hg]
  · rintro ⟨hns, s, hs, rfl⟩
    simp only at hns hs
    subst hns
    let φ : (I → Ty) → Ty := fun g => if g ∈ F then s (hj g).choose else g pick
    have hφ : Valid L φ ns := by
      have hs' : ∀ g ∈ F, (s (hj g).choose).WF ns (q g).2 ∧ (s (hj g).choose).Below (q g).1 := fun g hg =>
        hs _ _ _ (by rw [List.getElem?_map, (hj g).choose_spec hg]; rfl)
      refine ⟨by simp, fun g k hk h => ?_, fun g m _ h => ?_⟩
      · show (ite _ _ _ : Ty).WF _ _
        split
        · next hg => exact (hq g hg).2.2 k hk h _ _ (hs' g hg).1
        · exact h pick
      · show (ite _ _ _ : Ty).Below _
        split
        · next hg => exact (hs' g hg).2.mono ((hq g hg).2.1 m h)
        · exact h pick
    have hφ' : Valid L φ ([] ++ ns) := hφ
    obtain ⟨n', hn', _, h'⟩ := H φ (Valid.prefix hφ' (by simp))
    have e₁ : n' = ns := (hn' pick).symm.trans (hn pick)
    subst e₁
    obtain ⟨d', h₂, h₃⟩ := h' φ hφ' (Agree.refl _ _)
    have := hfill u s φ hu (fun g hg => by show s _ = ite _ _ _; rw [ite_eq_left hg]) D hD
    rw [this.eq h₂]; exact h₃

/-! ## A functor in a module, passed to a functor -/

theorem has_intro {e : ExpF} {K : List Kind} {Γ : Den} {ns : List Kind} {d : Den} (h : (Step Typing).has e K Γ ns d) : HasDen e K Γ ns d :=
  typing_intro.1 _ _ _ _ _ h

private def sEmp : SigF := .base ⟨[], .nil, none⟩
private def sV : SigF := .base ⟨[], .cons "v" .int .nil, none⟩
/-- `{mk : (Y : {}) -> {v : int}}` -/
private def sMk : SigF := .func "mk" sEmp sV sEmp
private def recV : Ty := .cons "v" .int .nil
/-- `fun (Y : {}) => {v = 1}` -/
def mk1 : ExpF := .fn sEmp (.ext .emp "v" .int)
/-- `H = fun (P : {mk : (Y : {}) -> {v : int}}) => (P.mk {}).v; H {mk = fun (Y : {}) => {v = 1}}` -/
def higher : ExpF := .app (.fn sMk (.dot (.app (.dot (.var 0) "mk") .emp) "v")) (.ext .emp "mk" mk1)

private theorem emp_ty {K : List Kind} {Γ : Den} : HasDen .emp K Γ [] (.sm (.rcd .nil)) := has_intro ⟨rfl, rfl⟩
private theorem self_emp {K : List Kind} {Γ : Den} : SelfF sEmp K Γ (.sm (.rcd .nil)) := ⟨.nil, ⟨.nil, rfl, rfl⟩, .inl ⟨rfl, rfl⟩, trivial⟩
private theorem self_v {K : List Kind} {Γ : Den} : SelfF sV K Γ (.sm (.rcd recV)) :=
  ⟨recV, ⟨recV, ⟨.int, .nil, rfl, rfl, rfl⟩, rfl⟩, .inl ⟨rfl, rfl⟩, ⟨by simp, trivial, trivial, trivial⟩⟩
private theorem wf_emp : sEmp.WF := ⟨by decide, by decide, by simp [sEmp, SigF.funLabels], by simp [sEmp, SigF.sig]⟩
private theorem wf_v : sV.WF := ⟨by decide, by decide, by simp [sV, SigF.funLabels], by simp [sV, SigF.sig]⟩
private theorem wf_mk : sMk.WF := ⟨by decide, by decide, by simp [sMk, sEmp, SigF.funLabels, SigF.sig, Sig.labels, WTy.labels], by simp [sMk, sEmp, SigF.sig]⟩
private theorem mat_emp {K : List Kind} {Γ : Den} : Typing.mat sEmp K Γ (.sm (.rcd .nil)) (fun _ => .nil) :=
  typing_intro.2 _ _ _ _ _ ⟨.nil, .nil, .nil, .inl ⟨rfl, rfl⟩, rfl, ⟨.nil, rfl, fun i l h => by simp [sEmp, SigF.sig] at h, trivial, (fun ls h => (by cases h)), fun _ _ h => (by cases h)⟩, trivial, fun _ _ => rfl⟩
private theorem body1 {K : List Kind} {Γ : Den} : HasDen (.ext .emp "v" .int) K Γ [] (.sm (.rcd recV)) :=
  has_intro ⟨rfl, .sm (.rcd .nil), .nil, .nil, .sm .int, [], [], emp_ty, .inl ⟨rfl, rfl⟩, trivial, trivial, by simp [Den.labels], has_intro ⟨rfl, rfl⟩, trivial,
    .inl ⟨.int, rfl, .inl ⟨rfl, rfl⟩⟩⟩

/-- It has type `int`. -/
theorem higher_ty : HasDen higher [] .nil [] (.sm .int) := by
  -- the parameter `P`
  let P : Den := .mod .nil (sMk.funs (fun i => .con i) (.bind (typesOf sMk fun i => .con i) .nil) (.tail false) 0)
  have hP : SelfF sMk [] .nil P := by
    refine ⟨.nil, ⟨.nil, rfl, rfl⟩, .inr ⟨?_, by simp [sMk, SigF.funs]⟩, trivial, by simp [sEmp, SigF.funs, Den.labels], ⟨wf_emp, trivial, trivial⟩, trivial⟩
    simp only [P, List.length_nil, Nat.zero_add]; rfl
  have wP : P.WF [] := ⟨trivial, by simp [sEmp, SigF.funs, Den.labels], ⟨wf_emp, trivial, trivial⟩, trivial⟩
  -- the body: `(P.mk {}).v`
  have hbody : HasDen (.dot (.app (.dot (.var 0) "mk") .emp) "v") [] (.bind P .nil) [] (.sm .int) := by
    refine has_intro ⟨rfl, .sm (.rcd recV), recV, .nil, [], has_intro (.inr ⟨.fct sEmp (.any sV) (.bind (typesOf sMk fun i => .con i) .nil), .sm (.rcd .nil), [], [], ?_, ⟨wf_emp, trivial, trivial⟩, emp_ty, trivial,
      sEmp, .any sV, _, rfl, (fun h => by cases h), fun _ => .nil, _, .sm (.rcd recV), mat_emp, self_emp, has_intro ⟨rfl, wf_v, self_v⟩, rfl⟩), .inl ⟨rfl, rfl⟩,
      ⟨by simp, trivial, trivial, trivial⟩, .inl ⟨.int, rfl, rfl⟩⟩
    exact has_intro ⟨rfl, P, .nil, _, [], has_intro ⟨rfl, P, rfl, .inr ⟨fun _ _ _ h => (nomatch (show Den.mod _ _ = Den.poly _ _ _ from h)), rfl⟩⟩, .inr ⟨rfl, by simp [sMk, SigF.funs]⟩, wP, .inr ⟨_, rfl, .inr ⟨fun _ _ _ h => (by cases h), rfl⟩⟩⟩
  -- the argument
  have harg : HasDen (.ext .emp "mk" mk1) [] .nil [] (.mod .nil (.field "mk" (.fct sEmp (.ext .emp "v" .int) .nil) .nil)) :=
    has_intro ⟨rfl, .sm (.rcd .nil), .nil, .nil, .fct sEmp (.ext .emp "v" .int) .nil, [], [], emp_ty, .inl ⟨rfl, rfl⟩, trivial, trivial, by simp [Den.labels],
      has_intro ⟨rfl, rfl, wf_emp, _, [], _, self_emp, body1⟩, ⟨wf_emp, trivial⟩, .inr ⟨id, .inr ⟨rfl, by simp⟩⟩⟩
  refine has_intro (.inr ⟨.fct sMk _ .nil, _, [], [], has_intro ⟨rfl, rfl, wf_mk, P, [], _, hP, hbody⟩, ⟨wf_mk, trivial⟩, harg,
    ⟨trivial, by simp [Den.labels], ⟨wf_emp, trivial⟩, trivial⟩, sMk, _, .nil, rfl, (fun h => by cases h), fun _ => .nil, P, .sm .int, ?_, hP, hbody, rfl⟩)
  -- the argument matches: `mk` can be called and gives `{v : int}`
  refine typing_intro.2 _ _ _ _ _ ⟨.nil, _, .nil, .inr ⟨rfl, by simp⟩, rfl, ⟨.nil, rfl, fun i l h => by simp [sMk, sEmp, SigF.sig, SigF.at, SigF.wide] at h, trivial, (fun ls h => (by cases h)), fun _ _ h => (by cases h)⟩,
    ⟨⟨_, .sm (.rcd .nil), [], .sm (.rcd recV), fun _ => .nil, rfl, wf_emp, wf_v, self_emp,
      ⟨sEmp, _, _, rfl, (fun h => by cases h), fun _ => .nil, .sm (.rcd .nil), .sm (.rcd recV), mat_emp, self_emp, body1, rfl⟩, (fun h => by cases h), ?_⟩, trivial⟩, fun _ _ => rfl⟩
  exact typing_intro.2 _ _ _ _ _ ⟨recV, .nil, recV, .inl ⟨rfl, rfl⟩, rfl, ⟨recV, rfl, fun i l h => by simp [sV, SigF.sig] at h, ⟨⟨.int, rfl, rfl⟩, trivial⟩, (fun ls h => (by cases h)), fun _ _ h => (by cases h)⟩,
    trivial, fun _ _ => rfl⟩

end OneML.Principal
