import OneML.PrincipalMerge

/-!
# Overlays, scopes and functors (for `OneML/PrincipalProof.lean`)

An answer `φ` for the places where types differ is *valid* for the constants `K` if it keeps what all the types have in common: their kind, the labels
of the program that they lack, and the scope they stay in. This file shows that an overlay with a valid answer is well-formed, that a valid answer
extends to more constants (`Valid.extend`), and that it can be pulled back through the call of a functor (`merge_subst`).
-/

namespace OneML.Principal

open Ty

/-! ## Scopes and substitution -/

namespace Ty

theorem WF.weaken {K : List Kind} (ms : List Kind) : ∀ {t : Ty} {k : Kind}, t.WF K k → t.WF (K ++ ms) k
  | .int, .ty, _ | .bool, .ty, _ | .nil, .row _, _ => trivial
  | .con i, .ty, h => by
    simp only [WF] at h ⊢; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]
  | .con i, .row _, ⟨ls, h, h'⟩ => ⟨ls, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h], h'⟩
  | .arr _ _, .ty, h => ⟨h.1.weaken ms, h.2.weaken ms⟩
  | .typ a, .ty, h => WF.weaken (t := a) ms h
  | .rcd r, .ty, h => WF.weaken (t := r) ms h
  | .cons _ _ _, .row _, ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂.weaken ms, h₃.weaken ms, h₄⟩

theorem WF.strengthen {K ms : List Kind} : ∀ {t : Ty} {k : Kind}, t.WF (K ++ ms) k → t.Below K.length → t.WF K k
  | .int, .ty, _, _ | .bool, .ty, _, _ | .nil, .row _, _, _ => trivial
  | .con i, .ty, h, h' => by simp only [WF] at h ⊢; rwa [List.getElem?_append_left h'] at h
  | .con i, .row _, ⟨ls, h, h₂⟩, h' => ⟨ls, by rwa [List.getElem?_append_left h'] at h, h₂⟩
  | .arr _ _, .ty, h, h' => ⟨h.1.strengthen h'.1, h.2.strengthen h'.2⟩
  | .typ a, .ty, h, h' => WF.strengthen (t := a) h h'
  | .rcd r, .ty, h, h' => WF.strengthen (t := r) h h'
  | .cons _ _ _, .row _, ⟨h₁, h₂, h₃, h₄⟩, h' => ⟨h₁, h₂.strengthen h'.1, h₃.strengthen h'.2, h₄⟩

theorem Below.mono {n n' : Nat} (h : n ≤ n') : ∀ {t : Ty}, t.Below n → t.Below n'
  | .con _, h' => Nat.lt_of_lt_of_le h' h
  | .arr _ _, h' => ⟨h'.1.mono h, h'.2.mono h⟩
  | .typ a, h' => Below.mono (t := a) h h'
  | .rcd r, h' => Below.mono (t := r) h h'
  | .cons _ _ _, h' => ⟨h'.1.mono h, h'.2.mono h⟩
  | .int, _ | .bool, _ | .nil, _ | .unk _, _ => trivial

theorem insert_subst (s : Nat → Ty) {l : String} {a : Ty} : ∀ {r : Ty}, r.look l = none → (r.insert l a).subst s = (r.subst s).insert l (a.subst s) := by
  intro r
  induction r with
  | cons m c r _ ih =>
    intro h
    by_cases h₁ : l = m
    · subst h₁; simp [look] at h
    · by_cases h₂ : l < m
      · simp [insert, h₂, subst]
      · simp only [insert, h₂, ite_false, subst]; rw [ih (by simpa [look, h₁] using h), insert_comm h₁]
  | _ => intro _; simp [insert, subst]

theorem insert_fillIn (s : Nat → Ty) {l : String} {a : Ty} : ∀ {r : Ty}, r.look l = none → (r.insert l a).fillIn s = (r.fillIn s).insert l (a.fillIn s) := by
  intro r
  induction r with
  | cons m c r _ ih =>
    intro h
    by_cases h₁ : l = m
    · subst h₁; simp [look] at h
    · by_cases h₂ : l < m
      · simp [insert, h₂, fillIn]
      · simp only [insert, h₂, ite_false, fillIn]; rw [ih (by simpa [look, h₁] using h), insert_comm h₁]
  | _ => intro _; simp [insert, fillIn]

theorem subst_WF {K K' : List Kind} {s : Nat → Ty} (hs : ∀ i k, K[i]? = some k → (s i).WF K' k) : ∀ {t : Ty} {k : Kind}, t.WF K k → (t.subst s).WF K' k
  | .int, .ty, _ | .bool, .ty, _ | .nil, .row _, _ => trivial
  | .con i, .ty, h => hs i _ h
  | .con i, .row _, ⟨_, h, h'⟩ => (hs i _ h).mono_row h'
  | .arr _ _, .ty, h => ⟨subst_WF hs h.1, subst_WF hs h.2⟩
  | .typ a, .ty, h => subst_WF (t := a) hs h
  | .rcd r, .ty, h => subst_WF (t := r) hs h
  | .cons _ _ _, .row _, ⟨h₁, h₂, h₃, _⟩ => WF_insert h₁ (subst_WF hs h₂) (subst_WF hs h₃)

theorem below_subst {n n' : Nat} {s : Nat → Ty} (hs : ∀ i, i < n → (s i).Below n') : ∀ {t : Ty}, t.Below n → (t.subst s).Below n'
  | .con i, h => hs i h
  | .arr _ _, h => ⟨below_subst hs h.1, below_subst hs h.2⟩
  | .typ a, h => below_subst (t := a) hs h
  | .rcd r, h => below_subst (t := r) hs h
  | .cons _ _ _, h => below_insert.mpr ⟨below_subst hs h.1, below_subst hs h.2⟩
  | .int, _ | .bool, _ | .nil, _ | .unk _, _ => trivial

theorem insert_above {K : List Kind} {l : String} {a : Ty} : ∀ {r : Ty} {ls : List String}, r.WF K (.row ls) → r.Above l → r.insert l a = cons l a r
  | .cons m _ _, _, _, h => by simp [insert, show l < m from h]
  | .nil, _, _, _ | .con _, _, _, _ => rfl

/-- Substituting twice, where the result puts back what was there. -/
theorem subst_subst_id {K K' : List Kind} {s s' : Nat → Ty} (hs : ∀ i k, K[i]? = some k → (s i).WF K' k)
    (h : ∀ i, i < K.length → (s i).subst s' = .con i) : ∀ {t : Ty} {k : Kind}, t.WF K k → (t.subst s).subst s' = t
  | .int, _, _ | .bool, _, _ | .nil, _, _ => rfl
  | .con i, .ty, h' => h i (List.getElem?_eq_some_iff.mp h').1
  | .con i, .row _, ⟨_, h', _⟩ => h i (List.getElem?_eq_some_iff.mp h').1
  | .arr _ _, .ty, h' => by simp only [subst, subst_subst_id hs h h'.1, subst_subst_id hs h h'.2]
  | .typ a, .ty, h' => by simp only [subst, subst_subst_id (t := a) hs h h']
  | .rcd r, .ty, h' => by simp only [subst, subst_subst_id (t := r) hs h h']
  | .cons l a r, .row ls, ⟨h₁, h₂, h₃, h₄⟩ => by
    rw [subst, insert_subst _ (look_of_WF (subst_WF hs h₃) List.mem_cons_self), subst_subst_id hs h h₂, subst_subst_id hs h h₃, insert_above h₃ h₄]

theorem subst_id {K : List Kind} {s : Nat → Ty} (h : ∀ i, i < K.length → s i = .con i) : ∀ {t : Ty} {k : Kind}, t.WF K k → t.subst s = t
  | .int, _, _ | .bool, _, _ | .nil, _, _ => rfl
  | .con i, .ty, h' => h i (List.getElem?_eq_some_iff.mp h').1
  | .con i, .row _, ⟨_, h', _⟩ => h i (List.getElem?_eq_some_iff.mp h').1
  | .arr _ _, .ty, h' => by simp only [subst, subst_id h h'.1, subst_id h h'.2]
  | .typ a, .ty, h' => by simp only [subst, subst_id (t := a) h h']
  | .rcd r, .ty, h' => by simp only [subst, subst_id (t := r) h h']
  | .cons l a r, .row ls, ⟨_, h₂, h₃, h₄⟩ => by rw [subst, subst_id h h₂, subst_id h h₃, insert_above h₃ h₄]

end Ty

/-! ## Valid answers -/

def Kind.lacks : Kind → List String
  | .ty => []
  | .row ls => ls

section
variable {I : Type} [Nonempty I] {L : List String}

/-- Scopes below `b` are not told apart. -/
structure Valid (L : List String) (φ : (I → Ty) → Ty) (K : List Kind) (b : Nat := 0) : Prop where
  base : b ≤ K.length
  wf : ∀ f k, (∀ l ∈ k.lacks, l ∈ L) → (∀ i, (f i).WF K k) → (φ f).WF K k
  below : ∀ f n, b ≤ n → (∀ i, (f i).Below n) → (φ f).Below n

variable {b : Nat}

theorem kind_of_look {K : List Kind} {l : String} : ∀ {r : Ty} {k : Kind}, r.WF K k → (r.look l).isSome → ∃ ls, k = .row ls
  | .cons _ _ _, .row ls, _, _ => ⟨ls, rfl⟩
  | .cons _ _ _, .ty, h, _ => h.elim

theorem merge_WF₂ {φ : (I → Ty) → Ty} {K K₂ : List Kind} (hφ : ∀ f k, (∀ l ∈ k.lacks, l ∈ L) → (∀ i, (f i).WF K k) → (φ f).WF K₂ k)
    (hatom : ∀ c k, Atom c → (∀ l ∈ k.lacks, l ∈ L) → (I → c.WF K k) → c.WF K₂ k) (f : I → Ty) :
    ∀ k, (∀ l ∈ k.lacks, l ∈ L) → (∀ i, (f i).WF K k) → (merge L φ f).WF K₂ k := by
  induction f using family_induct (L := L) with
  | x_1 => infer_instance
  | atom c hc =>
    intro k hk h; rw [merge_atom φ hc]
    exact hatom c k hc hk h
  | arr a b iha ihb =>
    intro k hk h; rw [merge_arr]
    cases k with
    | ty => exact ⟨iha .ty (by simp [Kind.lacks]) fun i => (h i).1, ihb .ty (by simp [Kind.lacks]) fun i => (h i).2⟩
    | row _ => exact (h pick).elim
  | typ a ih =>
    intro k hk h; rw [merge_typ]
    cases k with
    | ty => exact ih .ty (by simp [Kind.lacks]) h
    | row _ => exact (h pick).elim
  | rcd a ih =>
    intro k hk h; rw [merge_rcd]
    cases k with
    | ty => exact ih (.row []) (by simp [Kind.lacks]) h
    | row _ => exact (h pick).elim
  | row l hl f hf iha ihr =>
    intro k hk h; rw [merge_look φ hl hf]
    obtain ⟨ls, rfl⟩ := kind_of_look (h pick) (hf pick)
    have hw := fun i => WF_look (h i) (fld_eq (hf i))
    refine WF_insert (hw pick).1 (iha .ty (by simp [Kind.lacks]) fun i => (hw i).2.1) (ihr (.row (l :: ls)) ?_ fun i => (hw i).2.2)
    intro l' h'; rcases List.mem_cons.mp h' with rfl | h'
    · exact hl
    · exact hk l' h'
  | differ f hd => intro k hk h; rw [merge_differ φ hd]; exact hφ f k hk h

theorem merge_WF {φ : (I → Ty) → Ty} {K : List Kind} (hφ : Valid L φ K b) (f : I → Ty) :
    ∀ k, (∀ l ∈ k.lacks, l ∈ L) → (∀ i, (f i).WF K k) → (merge L φ f).WF K k := merge_WF₂ hφ.wf (fun _ _ _ _ h => h pick) f

theorem merge_below {φ : (I → Ty) → Ty} {n : Nat} (hφ : ∀ f, (∀ i, (f i).Below n) → (φ f).Below n) (f : I → Ty) :
    (∀ i, (f i).Below n) → (merge L φ f).Below n := by
  induction f using family_induct (L := L) with
  | x_1 => infer_instance
  | atom c hc => intro h; rw [merge_atom φ hc]; exact h pick
  | arr a b iha ihb => intro h; rw [merge_arr]; exact ⟨iha fun i => (h i).1, ihb fun i => (h i).2⟩
  | typ a ih => intro h; rw [merge_typ]; exact ih h
  | rcd a ih => intro h; rw [merge_rcd]; exact ih h
  | row l hl f hf iha ihr =>
    intro h; rw [merge_look φ hl hf]
    exact below_insert.mpr ⟨iha fun i => below_look (h i) (fld_eq (hf i)), ihr fun i => below_without (h i)⟩
  | differ f hd => intro h; rw [merge_differ φ hd]; exact hφ f h

/-- An overlay asks only about types of the same scope. -/
theorem merge_congr {φ φ' : (I → Ty) → Ty} {K : List Kind}
    (H : ∀ f k, (∀ l ∈ k.lacks, l ∈ L) → (∀ i, (f i).WF K k) → Differ L f → φ' f = φ f) (f : I → Ty) :
    ∀ k, (∀ l ∈ k.lacks, l ∈ L) → (∀ i, (f i).WF K k) → merge L φ' f = merge L φ f := by
  induction f using family_induct (L := L) with
  | x_1 => infer_instance
  | atom c hc => intros; rw [merge_atom _ hc, merge_atom _ hc]
  | arr a b iha ihb =>
    intro k hk h; rw [merge_arr, merge_arr]
    cases k with
    | ty => rw [iha .ty (by simp [Kind.lacks]) fun i => (h i).1, ihb .ty (by simp [Kind.lacks]) fun i => (h i).2]
    | row _ => exact (h pick).elim
  | typ a ih =>
    intro k hk h; rw [merge_typ, merge_typ]
    cases k with
    | ty => rw [ih .ty (by simp [Kind.lacks]) h]
    | row _ => exact (h pick).elim
  | rcd a ih =>
    intro k hk h; rw [merge_rcd, merge_rcd]
    cases k with
    | ty => rw [ih (.row []) (by simp [Kind.lacks]) h]
    | row _ => exact (h pick).elim
  | row l hl f hf iha ihr =>
    intro k hk h; rw [merge_look _ hl hf, merge_look _ hl hf]
    obtain ⟨ls, rfl⟩ := kind_of_look (h pick) (hf pick)
    have hw := fun i => WF_look (h i) (fld_eq (hf i))
    rw [iha .ty (by simp [Kind.lacks]) fun i => (hw i).2.1, ihr (.row (l :: ls)) ?_ fun i => (hw i).2.2]
    intro l' h'; rcases List.mem_cons.mp h' with rfl | h'
    · exact hl
    · exact hk l' h'
  | differ f hd => intro k hk h; rw [merge_differ _ hd, merge_differ _ hd]; exact H f k hk h hd

/-- The same overlays for types over `K`. -/
def Agree (L : List String) (K : List Kind) (φ φ' : (I → Ty) → Ty) : Prop :=
  ∀ f k, (∀ l ∈ k.lacks, l ∈ L) → (∀ i, (f i).WF K k) → merge L φ' f = merge L φ f

theorem Agree.refl (K : List Kind) (φ : (I → Ty) → Ty) : Agree L K φ φ := fun _ _ _ _ => rfl

theorem Agree.trans {K : List Kind} {ms : List Kind} {φ φ' φ'' : (I → Ty) → Ty} (h : Agree L K φ φ') (h' : Agree L (K ++ ms) φ' φ'') : Agree L K φ φ'' :=
  fun f k hk hf => (h' f k hk fun i => (hf i).weaken ms).trans (h f k hk hf)

theorem Agree.ty {K : List Kind} {φ φ' : (I → Ty) → Ty} (h : Agree L K φ φ') {f : I → Ty} (hf : ∀ i, (f i).WF K .ty) : merge L φ' f = merge L φ f :=
  h f .ty (by simp [Kind.lacks]) hf

theorem Valid.prefix {φ : (I → Ty) → Ty} {K ms : List Kind} (h : Valid L φ (K ++ ms) b) (hb : b ≤ K.length) : Valid L φ K b where
  base := hb
  wf f k hk hf := (h.wf f k hk fun i => (hf i).weaken ms).strengthen (h.below f _ hb fun i => below_of_WF (hf i))
  below := h.below

theorem Valid.ty {φ : (I → Ty) → Ty} {K : List Kind} (h : Valid L φ K b) {f : I → Ty} (hf : ∀ i, (f i).WF K .ty) : (merge L φ f).WF K .ty :=
  merge_WF h f .ty (by simp [Kind.lacks]) hf

open Classical in
/-- Constants that come into scope later: answer with the type of one member. -/
theorem Valid.extend {φ : (I → Ty) → Ty} {K : List Kind} (h : Valid L φ K b) (ms : List Kind) : ∃ φ', Valid L φ' (K ++ ms) b ∧ Agree L K φ φ' := by
  refine ⟨fun f => if ∀ i, (f i).Below K.length then φ f else f pick, ⟨by have := h.base; simp; omega, fun f k hk hf => ?_, fun f n hn hf => ?_⟩, ?_⟩
  · show (ite _ _ _ : Ty).WF _ _
    split
    · next hb => exact (h.wf f k hk fun i => (hf i).strengthen (hb i)).weaken ms
    · exact hf pick
  · show (ite _ _ _ : Ty).Below _
    split
    · exact h.below f n hn hf
    · exact hf pick
  · exact fun f => merge_congr (fun f k hk hf _ => ite_eq_left fun i => below_of_WF (hf i)) f

/-- Answering with the type of one member gives back that member. -/
theorem merge_proj {K : List Kind} (i : I) (f : I → Ty) : ∀ k, (∀ i, (f i).WF K k) → merge L (fun f => f i) f = f i := by
  induction f using family_induct (L := L) with
  | x_1 => infer_instance
  | atom c hc => intro k _; rw [merge_atom _ hc]
  | arr a b iha ihb =>
    intro k h; rw [merge_arr]
    cases k with
    | ty => rw [iha .ty fun i => (h i).1, ihb .ty fun i => (h i).2]
    | row _ => exact (h pick).elim
  | typ a ih =>
    intro k h; rw [merge_typ]
    cases k with
    | ty => rw [ih .ty h]
    | row _ => exact (h pick).elim
  | rcd a ih =>
    intro k h; rw [merge_rcd]
    cases k with
    | ty => rw [ih (.row []) h]
    | row _ => exact (h pick).elim
  | row l hl f hf iha ihr =>
    intro k h; rw [merge_look _ hl hf]
    obtain ⟨ls, rfl⟩ := kind_of_look (h pick) (hf pick)
    have hw := fun i => WF_look (h i) (fld_eq (hf i))
    rw [iha .ty fun i => (hw i).2.1, ihr (.row (l :: ls)) fun i => (hw i).2.2, insert_look_without (h i) (fld_eq (hf i))]
  | differ f hd => intro k _; rw [merge_differ _ hd]

/-! ## Through the call of a functor -/

/-- Make room for `m` parameters after the first `k` constants: `λβ. u` is `u` with the new types renamed. -/
def lift (k m : Nat) (i : Nat) : Ty := if i < k then .con i else .con (i + m)

theorem lift_WF (K ps ns : List Kind) : ∀ i k, (K ++ ns)[i]? = some k → (lift K.length ps.length i).WF (K ++ ps ++ ns) k := by
  intro i k h
  have key : ∀ j, (K ++ ps ++ ns)[j]? = some k → (Ty.con j).WF (K ++ ps ++ ns) k := fun j hj => by
    cases k with
    | ty => exact hj
    | row ls => exact ⟨ls, hj, fun _ h => h⟩
  unfold lift
  split
  · next hi => exact key i (by rw [List.append_assoc, List.getElem?_append_left hi]; rwa [List.getElem?_append_left hi] at h)
  · next hi =>
    have hi := Nat.le_of_not_lt hi
    refine key _ ?_
    rw [List.getElem?_append_right (by simp; omega)]
    rw [List.getElem?_append_right hi] at h
    rw [← h]; congr 1; simp; omega

theorem fill_WF {K ps ns : List Kind} {own : Nat → Ty} (h : ∀ j k, ps[j]? = some k → (own j).WF K k) :
    ∀ i k, (K ++ ps ++ ns)[i]? = some k → (fill K.length ps.length own i).WF (K ++ ns) k := by
  intro i k h'
  have key : ∀ j, (K ++ ns)[j]? = some k → (Ty.con j).WF (K ++ ns) k := fun j hj => by
    cases k with
    | ty => exact hj
    | row ls => exact ⟨ls, hj, fun _ h => h⟩
  unfold fill
  split
  · next hi => exact key i (by rw [List.getElem?_append_left hi]; rwa [List.append_assoc, List.getElem?_append_left hi] at h')
  · next hi =>
    have hi := Nat.le_of_not_lt hi
    split
    · next hi' =>
      refine (h _ k ?_).weaken ns
      rw [List.append_assoc, List.getElem?_append_right hi, List.getElem?_append_left (by omega)] at h'; exact h'
    · next hi' =>
      have hi' := Nat.le_of_not_lt hi'
      refine key _ ?_
      rw [List.getElem?_append_right (by simp; omega)] at h'
      rw [List.getElem?_append_right (by omega), ← h']; congr 1; simp; omega

theorem fill_lift (K ps ns : List Kind) (own : Nat → Ty) (i : Nat) :
    (lift K.length ps.length i).subst (fill K.length ps.length own) = .con i := by
  unfold lift
  split
  · next h => simp [subst, fill, h]
  · next h => simp only [subst, fill, show ¬ i + ps.length < K.length by omega, show ¬ i + ps.length < K.length + ps.length by omega, ite_false, Nat.add_sub_cancel]

/-- The answer for the body of a functor: overlay the results of the calls, and take that as a function of the parameters and the new types. -/
noncomputable def pull (L : List String) (K ps : List Kind) (φ : (I → Ty) → Ty) (own : I → Nat → Ty) (f : I → Ty) : Ty :=
  (merge L φ fun i => (f i).subst (fill K.length ps.length (own i))).subst (lift K.length ps.length)

variable {φ : (I → Ty) → Ty} {K ps ns : List Kind} {own : I → Nat → Ty}

theorem pull_valid (hb : b ≤ K.length) (hφ : Valid L φ (K ++ ns) b) (ho : ∀ i j k, ps[j]? = some k → (own i j).WF K k) : Valid L (pull L K ps φ own) (K ++ ps ++ ns) b where
  base := by simp; omega
  wf f k hk hf := subst_WF (lift_WF K ps ns) (merge_WF hφ _ k hk fun i => subst_WF (fill_WF (ho i)) (hf i))
  below f n hn hf := by
    have hp : ∀ i j, j < ps.length → (own i j).Below K.length := fun i j hj => below_of_WF (ho i j _ (List.getElem?_eq_getElem hj))
    by_cases h₁ : n ≤ K.length
    · refine below_subst (n := n) (fun i hi => ?_) (merge_below (fun f => hφ.below f n hn) _ fun i => below_subst (n := n) (fun j hj => ?_) (hf i))
      · simp only [lift, show i < K.length by omega, ite_true]; exact hi
      · simp only [fill, show j < K.length by omega, ite_true]; exact hj
    · by_cases h₂ : n ≤ K.length + ps.length
      · refine Below.mono (n := K.length) (by omega) (below_subst (n := K.length) (fun i hi => ?_)
          (merge_below (fun f => hφ.below f _ (by omega)) _ fun i => below_subst (n := n) (fun j hj => ?_) (hf i)))
        · simp only [lift, hi, ite_true]; exact hi
        · unfold fill; split
          · assumption
          · rw [ite_eq_left (by omega)]; exact hp i _ (by omega)
      · refine below_subst (n := n - ps.length) (fun i hi => ?_) (merge_below (fun f => hφ.below f _ (by omega)) _ fun i => below_subst (n := n) (fun j hj => ?_) (hf i))
        · unfold lift; split
          · show i < n; omega
          · show i + ps.length < n; omega
        · unfold fill; split
          · show j < _; omega
          · split
            · exact (hp i _ (by omega)).mono (by omega)
            · show j - ps.length < _; omega

theorem pull_agree (hb : b ≤ K.length) (hφ : Valid L φ (K ++ ns) b) (ho : ∀ i j k, ps[j]? = some k → (own i j).WF K k) : Agree L K φ (pull L K ps φ own) := by
  refine fun f => merge_congr (fun f k hk hf hd => ?_) f
  have e : (fun i => (f i).subst (fill K.length ps.length (own i))) = f :=
    funext fun i => subst_id (fun j hj => by simp [fill, hj]) (hf i)
  rw [pull, e, subst_id (K := K) (fun j hj => by simp [lift, hj]) (merge_WF (hφ.prefix hb) f k hk hf), merge_differ φ hd]

/-- **An overlay of results is a result of an overlay.** -/
theorem merge_subst (hb : b ≤ K.length) (hφ : Valid L φ (K ++ ns) b) (ho : ∀ i j k, ps[j]? = some k → (own i j).WF K k) {own' : Nat → Ty}
    (ho' : ∀ j, j < ps.length → own' j = merge L φ fun i => own i j) (b : I → Ty) :
    ∀ k, (∀ l ∈ k.lacks, l ∈ L) → (∀ i, (b i).WF (K ++ ps ++ ns) k) →
      merge L φ (fun i => (b i).subst (fill K.length ps.length (own i))) = (merge L (pull L K ps φ own) b).subst (fill K.length ps.length own') := by
  have hv := pull_valid (ps := ps) hb hφ ho
  induction b using family_induct (L := L) with
  | x_1 => infer_instance
  | atom c hc =>
    intro k _ _; rw [merge_atom _ hc]
    cases c with
    | con c =>
      simp only [subst, fill]
      by_cases h₁ : c < K.length
      · simp only [h₁, ite_true]; exact merge_atom φ trivial
      · by_cases h₂ : c < K.length + ps.length
        · simp only [h₁, h₂, ite_true, ite_false]; exact (ho' _ (by omega)).symm
        · simp only [h₁, h₂, ite_false]; exact merge_atom φ trivial
    | int => exact merge_atom φ trivial
    | bool => exact merge_atom φ trivial
    | nil => exact merge_atom φ trivial
    | _ => exact hc.elim
  | arr a b iha ihb =>
    intro k hk h
    cases k with
    | ty =>
      simp only [subst, merge_arr]
      rw [iha .ty (by simp [Kind.lacks]) fun i => (h i).1, ihb .ty (by simp [Kind.lacks]) fun i => (h i).2]
    | row _ => exact (h pick).elim
  | typ a ih =>
    intro k hk h
    cases k with
    | ty => simp only [subst, merge_typ]; rw [ih .ty (by simp [Kind.lacks]) h]
    | row _ => exact (h pick).elim
  | rcd a ih =>
    intro k hk h
    cases k with
    | ty => simp only [subst, merge_rcd]; rw [ih (.row []) (by simp [Kind.lacks]) h]
    | row _ => exact (h pick).elim
  | row l hl b hb iha ihr =>
    intro k hk h
    obtain ⟨ls, rfl⟩ := kind_of_look (h pick) (hb pick)
    have hw := fun i => WF_look (h i) (fld_eq (hb i))
    have hk' : ∀ l' ∈ (Kind.row (l :: ls)).lacks, l' ∈ L := fun l' h' => by
      rcases List.mem_cons.mp h' with rfl | h'
      · exact hl
      · exact hk l' h'
    have e : (fun i => (b i).subst (fill K.length ps.length (own i))) =
        fun i => (((b i).without [l]).subst (fill K.length ps.length (own i))).insert l ((fld l (b i)).subst (fill K.length ps.length (own i))) :=
      funext fun i => by
        rw [← insert_subst _ (look_of_WF (hw i).2.2 List.mem_cons_self), insert_look_without (h i) (fld_eq (hb i))]
    rw [e, merge_insert φ hl fun i => look_of_WF (subst_WF (fill_WF (ho i)) (hw i).2.2) List.mem_cons_self, merge_look _ hl hb,
      insert_subst _ (look_of_WF (merge_WF hv _ _ hk' fun i => (hw i).2.2) List.mem_cons_self),
      iha .ty (by simp [Kind.lacks]) fun i => (hw i).2.1, ihr _ hk' fun i => (hw i).2.2]
  | differ b hd =>
    intro k hk h
    rw [merge_differ _ hd, pull, subst_subst_id (lift_WF K ps ns) (fun i _ => fill_lift K ps ns own' i)
      (merge_WF hφ _ k hk fun i => subst_WF (fill_WF (ho i)) (h i))]

end

end OneML.Principal
