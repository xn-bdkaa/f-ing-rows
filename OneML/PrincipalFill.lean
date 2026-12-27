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

theorem WF.weaken {K : List Kind} (ms : List Kind) {o : Option Nat} : ∀ {t : Ty} {k : Kind}, t.WF K k o → t.WF (K ++ ms) k o
  | .int, .ty, _ | .bool, .ty, _ | .nil, .row _, _ => trivial
  | .con i, .ty, h | .con i, .con _, h => by
    simp only [WF] at h ⊢; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]
  | .con i, .row _, ⟨ls, h, h'⟩ => ⟨ls, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h], h'⟩
  | .arr _ _, .ty, h => ⟨h.1.weaken ms, h.2.weaken ms⟩
  | .typ a, .ty, h => WF.weaken (t := a) ms h
  | .rcd r, .ty, h => WF.weaken (t := r) ms h
  | .cons _ _ _, .row _, ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂.weaken ms, h₃.weaken ms, h₄⟩
  | .app i _, .ty, h => ⟨h.1.imp (fun _ h' => by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h').1]; exact h') fun _ h => h, h.2.weaken ms⟩
  | .lam _ b, .con _, h => ⟨h.1, WF.weaken (t := b) ms h.2⟩
  | .bv _ _, .ty, h => h

theorem WF.strengthen {K ms : List Kind} {o : Option Nat} : ∀ {t : Ty} {k : Kind}, t.WF (K ++ ms) k o → t.Below K.length → t.WF K k o
  | .int, .ty, _, _ | .bool, .ty, _, _ | .nil, .row _, _, _ => trivial
  | .con i, .ty, h, h' | .con i, .con _, h, h' => by simp only [WF] at h ⊢; rwa [List.getElem?_append_left h'] at h
  | .con i, .row _, ⟨ls, h, h₂⟩, h' => ⟨ls, by rwa [List.getElem?_append_left h'] at h, h₂⟩
  | .arr _ _, .ty, h, h' => ⟨h.1.strengthen h'.1, h.2.strengthen h'.2⟩
  | .typ a, .ty, h, h' => WF.strengthen (t := a) h h'
  | .rcd r, .ty, h, h' => WF.strengthen (t := r) h h'
  | .cons _ _ _, .row _, ⟨h₁, h₂, h₃, h₄⟩, h' => ⟨h₁, h₂.strengthen h'.1, h₃.strengthen h'.2, h₄⟩
  | .app i _, .ty, h, h' => ⟨h.1.imp (fun _ h => by rwa [List.getElem?_append_left h'.1] at h) fun _ h => h, h.2.strengthen h'.2⟩
  | .lam _ b, .con _, h, h' => ⟨h.1, WF.strengthen (t := b) h.2 h'⟩
  | .bv _ _, .ty, h, _ => h

theorem Below.mono {n n' : Nat} (h : n ≤ n') : ∀ {t : Ty}, t.Below n → t.Below n'
  | .con _, h' => Nat.lt_of_lt_of_le h' h
  | .arr _ _, h' => ⟨h'.1.mono h, h'.2.mono h⟩
  | .typ a, h' => Below.mono (t := a) h h'
  | .rcd r, h' => Below.mono (t := r) h h'
  | .cons _ _ _, h' => ⟨h'.1.mono h, h'.2.mono h⟩
  | .app _ _, h' => ⟨Nat.lt_of_lt_of_le h'.1 h, h'.2.mono h⟩
  | .lam _ b, h' => Below.mono (t := b) h h'
  | .int, _ | .bool, _ | .nil, _ | .unk _, _ | .bv _ _, _ => trivial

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

theorem subst_WF {K K' : List Kind} {s : Nat → Ty} (hs : ∀ i k, K[i]? = some k → (s i).WF K' k) {o : Option Nat} : ∀ {t : Ty} {k : Kind}, t.WF K k o → (t.subst s).WF K' k o
  | .int, .ty, _ | .bool, .ty, _ | .nil, .row _, _ => trivial
  | .con i, .ty, h | .con i, .con _, h => (hs i _ h).relax
  | .con i, .row _, ⟨_, h, h'⟩ => ((hs i _ h).mono_row h').relax
  | .arr _ _, .ty, h => ⟨subst_WF hs h.1, subst_WF hs h.2⟩
  | .typ a, .ty, h => subst_WF (t := a) hs h
  | .rcd r, .ty, h => subst_WF (t := r) hs h
  | .cons _ _ _, .row _, ⟨h₁, h₂, h₃, _⟩ => WF_insert h₁ (subst_WF hs h₂) (subst_WF hs h₃)
  | .app i _, .ty, h => h.1.elim fun _ h' => appTy_WF (hs i _ h'.1) (subst_WF hs h.2) (shape_subst s h'.2)
  | .lam _ b, .con _, h => ⟨h.1, subst_WF (t := b) hs h.2⟩
  | .bv _ _, .ty, h => h

theorem subst_inst {K K' : List Kind} {s : Nat → Ty} (hs : ∀ i k, K[i]? = some k → (s i).WF K' k) {m : Nat} {a : Ty} (ha : a.Shape m) : ∀ {b : Ty} {k : Kind}, b.WF K k (some m) →
    (b.inst a).subst s = (b.subst s).inst (a.subst s)
  | .int, _, _ | .bool, _, _ | .nil, _, _ => rfl
  | .con i, .ty, h | .con i, .con _, h => (inst_closed (hs i _ h)).symm
  | .con i, .row _, ⟨_, h, _⟩ => (inst_closed (hs i _ h)).symm
  | .arr _ _, .ty, h => by simp only [inst, subst, subst_inst hs ha h.1, subst_inst hs ha h.2]
  | .typ b, .ty, h => by simp only [inst, subst, subst_inst hs ha (b := b) (k := .ty) h]
  | .rcd b, .ty, h => by simp only [inst, subst, subst_inst hs ha (b := b) (k := .row []) h]
  | .cons l b r, .row _, h => by simp only [inst, subst]; rw [inst_insert (subst_WF hs h.2.2.1), subst_inst hs ha h.2.1, subst_inst hs ha h.2.2.1]
  | .app i b, .ty, h => by simp only [inst, subst]; obtain ⟨⟨_, h₁, h₂⟩, h⟩ := h; rw [inst_appTy (hs i _ h₁) (shape_subst s h₂), subst_inst hs ha h]
  | .lam _ b, .con _, _ => rfl
  | .bv _ _, .ty, h => by obtain ⟨h, _⟩ := h; cases h; exact nth_subst s ha

theorem subst_appTy {K K' : List Kind} {s : Nat → Ty} (hs : ∀ i k, K[i]? = some k → (s i).WF K' k) {m : Nat} {h a : Ty} (hh : h.WF K (.con m)) (ha : a.Shape m) :
    (appTy h a).subst s = appTy (h.subst s) (a.subst s) := by
  cases h with
  | con i => rfl
  | lam m' b => obtain ⟨rfl, hh⟩ := hh; exact subst_inst hs ha (b := b) (k := .ty) hh
  | _ => exact hh.elim

theorem below_subst {n n' : Nat} {s : Nat → Ty} (hs : ∀ i, i < n → (s i).Below n') : ∀ {t : Ty}, t.Below n → (t.subst s).Below n'
  | .con i, h => hs i h
  | .arr _ _, h => ⟨below_subst hs h.1, below_subst hs h.2⟩
  | .typ a, h => below_subst (t := a) hs h
  | .rcd r, h => below_subst (t := r) hs h
  | .cons _ _ _, h => below_insert.mpr ⟨below_subst hs h.1, below_subst hs h.2⟩
  | .app c _, h => below_appTy (hs c h.1) (below_subst hs h.2)
  | .lam _ b, h => below_subst (t := b) hs h
  | .int, _ | .bool, _ | .nil, _ | .unk _, _ | .bv _ _, _ => trivial

theorem insert_above {K : List Kind} {o : Option Nat} {l : String} {a : Ty} : ∀ {r : Ty} {ls : List String}, r.WF K (.row ls) o → r.Above l → r.insert l a = cons l a r
  | .cons m _ _, _, _, h => by simp [insert, show l < m from h]
  | .nil, _, _, _ | .con _, _, _, _ => rfl

/-- Substituting twice, where the result puts back what was there. -/
theorem subst_subst_id {K K' : List Kind} {s s' : Nat → Ty} (hs : ∀ i k, K[i]? = some k → (s i).WF K' k)
    (h : ∀ i, i < K.length → (s i).subst s' = .con i) : ∀ {t : Ty} {k : Kind} {o : Option Nat}, t.WF K k o → (t.subst s).subst s' = t
  | .int, _, _, _ | .bool, _, _, _ | .nil, _, _, _ | .bv _ _, _, _, _ => rfl
  | .con i, .ty, _, h' | .con i, .con _, _, h' => h i (List.getElem?_eq_some_iff.mp h').1
  | .con i, .row _, _, ⟨_, h', _⟩ => h i (List.getElem?_eq_some_iff.mp h').1
  | .arr _ _, .ty, _, h' => by simp only [subst, subst_subst_id hs h h'.1, subst_subst_id hs h h'.2]
  | .typ a, .ty, _, h' => by simp only [subst, subst_subst_id (t := a) hs h h']
  | .rcd r, .ty, _, h' => by simp only [subst, subst_subst_id (t := r) hs h h']
  | .app i a, .ty, _, h' => by
    obtain ⟨⟨_, h₁, _⟩, h'⟩ := h'
    have hi := h i (List.getElem?_eq_some_iff.mp h₁).1
    have hw := hs i _ h₁
    have ha := subst_subst_id hs h h'
    simp only [subst]
    generalize s i = c at hi hw
    cases c with
    | con j => simp only [appTy, subst] at hi ⊢; rw [hi, ha]
    | lam _ b => cases hi
    | _ => exact hw.elim
  | .lam _ b, .con _, _, h' => by simp only [subst, subst_subst_id (t := b) hs h h'.2]
  | .cons l a r, .row ls, _, ⟨h₁, h₂, h₃, h₄⟩ => by
    rw [subst, insert_subst _ (look_of_WF (subst_WF hs h₃) List.mem_cons_self), subst_subst_id hs h h₂, subst_subst_id hs h h₃, insert_above h₃ h₄]

theorem subst_id {K : List Kind} {s : Nat → Ty} (h : ∀ i, i < K.length → s i = .con i) : ∀ {t : Ty} {k : Kind} {o : Option Nat}, t.WF K k o → t.subst s = t
  | .int, _, _, _ | .bool, _, _, _ | .nil, _, _, _ | .bv _ _, _, _, _ => rfl
  | .con i, .ty, _, h' | .con i, .con _, _, h' => h i (List.getElem?_eq_some_iff.mp h').1
  | .con i, .row _, _, ⟨_, h', _⟩ => h i (List.getElem?_eq_some_iff.mp h').1
  | .arr _ _, .ty, _, h' => by simp only [subst, subst_id h h'.1, subst_id h h'.2]
  | .typ a, .ty, _, h' => by simp only [subst, subst_id (t := a) h h']
  | .rcd r, .ty, _, h' => by simp only [subst, subst_id (t := r) h h']
  | .app i a, .ty, _, h' => by rw [subst, subst_id h h'.2]; show appTy (s i) a = _; rw [h i h'.1.lt]; rfl
  | .lam _ b, .con _, _, h' => by simp only [subst, subst_id (t := b) h h'.2]
  | .cons l a r, .row ls, _, ⟨_, h₂, h₃, h₄⟩ => by rw [subst, subst_id h h₂, subst_id h h₃, insert_above h₃ h₄]

end Ty

/-! ## Valid answers -/

def Kind.lacks : Kind → List String
  | .row ls => ls
  | _ => []

/-- Kinds of the types that an answer is about: types, and rows that lack labels of the program -/
def Kind.In (L : List String) : Kind → Prop
  | .ty => True
  | .row ls => ∀ l ∈ ls, l ∈ L
  | .con _ => False

theorem Kind.In.ne {L : List String} {k : Kind} (h : k.In L) {m : Nat} : k ≠ .con m := by rintro rfl; exact h

section
variable {I : Type} [Nonempty I] {L : List String}

/-- Scopes below `b` are not told apart. -/
structure Valid (L : List String) (φ : (I → Ty) → Ty) (K : List Kind) (b : Nat := 0) : Prop where
  base : b ≤ K.length
  wf : ∀ f k, k.In L → (∀ i, (f i).WF K k) → (φ f).WF K k
  below : ∀ f n, b ≤ n → (∀ i, (f i).Below n) → (φ f).Below n

variable {b : Nat}

theorem kind_of_look {K : List Kind} {l : String} {o : Option Nat} : ∀ {r : Ty} {k : Kind}, r.WF K k o → (r.look l).isSome → ∃ ls, k = .row ls
  | .cons _ _ _, .row ls, _, _ => ⟨ls, rfl⟩
  | .cons _ _ _, .ty, h, _ | .cons _ _ _, .con _, h, _ => h.elim

theorem Takes.merge {φ : (I → Ty) → Ty} {K K₂ : List Kind} {c : Nat} {a : I → Ty} (hK : ∀ (c m : Nat), K[c]? = some (.con m) → K₂[c]? = some (.con m)) (h : ∀ i, Takes K c (a i)) : Takes K₂ c (merge L φ a) := by
  obtain ⟨m, h₁, _⟩ := h pick
  exact ⟨m, hK c m h₁, shape_merge φ fun i => by obtain ⟨m', h₂, h₃⟩ := h i; rw [h₁] at h₂; cases h₂; exact h₃⟩

theorem merge_WF₂ {φ : (I → Ty) → Ty} {K K₂ : List Kind} (hφ : ∀ f k, k.In L → (∀ i, (f i).WF K k) → (φ f).WF K₂ k)
    (hatom : ∀ c k, Atom c → k.In L → (I → c.WF K k) → c.WF K₂ k)
    (happ : ∀ (c m : Nat), K[c]? = some (.con m) → K₂[c]? = some (.con m)) (f : I → Ty) :
    ∀ k, k.In L → (∀ i, (f i).WF K k) → (merge L φ f).WF K₂ k := by
  induction f using family_induct (L := L) with
  | x_1 => infer_instance
  | atom c hc =>
    intro k hk h; rw [merge_atom φ hc]
    exact hatom c k hc hk h
  | arr a b iha ihb =>
    intro k hk h; rw [merge_arr]
    cases k with
    | ty => exact ⟨iha .ty (by simp [Kind.In]) fun i => (h i).1, ihb .ty (by simp [Kind.In]) fun i => (h i).2⟩
    | row _ | con _ => exact (h pick).elim
  | typ a ih =>
    intro k hk h; rw [merge_typ]
    cases k with
    | ty => exact ih .ty (by simp [Kind.In]) h
    | row _ | con _ => exact (h pick).elim
  | rcd a ih =>
    intro k hk h; rw [merge_rcd]
    cases k with
    | ty => exact ih (.row []) (by simp [Kind.In]) h
    | row _ | con _ => exact (h pick).elim
  | app c a ih =>
    intro k hk h; rw [merge_app]
    cases k with
    | ty => exact ⟨Takes.merge happ fun i => (h i).1, ih .ty (by simp [Kind.In]) fun i => (h i).2⟩
    | row _ | con _ => exact (h pick).elim
  | lam _ b _ => intro k hk h; cases k <;> first | exact hk.elim | exact (h pick).elim
  | row l hl f hf iha ihr =>
    intro k hk h; rw [merge_look φ hl hf]
    obtain ⟨ls, rfl⟩ := kind_of_look (h pick) (hf pick)
    have hw := fun i => WF_look (h i) (fld_eq (hf i))
    refine WF_insert (hw pick).1 (iha .ty (by simp [Kind.In]) fun i => (hw i).2.1) (ihr (.row (l :: ls)) ?_ fun i => (hw i).2.2)
    intro l' h'; rcases List.mem_cons.mp h' with rfl | h'
    · exact hl
    · exact hk l' h'
  | differ f hd => intro k hk h; rw [merge_differ φ hd]; exact hφ f k hk h

theorem merge_WF {φ : (I → Ty) → Ty} {K : List Kind} (hφ : Valid L φ K b) (f : I → Ty) :
    ∀ k, k.In L → (∀ i, (f i).WF K k) → (merge L φ f).WF K k := merge_WF₂ hφ.wf (fun _ _ _ _ h => h pick) (fun _ _ h => h) f

theorem merge_below {φ : (I → Ty) → Ty} {n : Nat} (hφ : ∀ f, (∀ i, (f i).Below n) → (φ f).Below n) (f : I → Ty) :
    (∀ i, (f i).Below n) → (merge L φ f).Below n := by
  induction f using family_induct (L := L) with
  | x_1 => infer_instance
  | atom c hc => intro h; rw [merge_atom φ hc]; exact h pick
  | arr a b iha ihb => intro h; rw [merge_arr]; exact ⟨iha fun i => (h i).1, ihb fun i => (h i).2⟩
  | typ a ih => intro h; rw [merge_typ]; exact ih h
  | rcd a ih => intro h; rw [merge_rcd]; exact ih h
  | app c a ih => intro h; rw [merge_app]; exact ⟨(h pick).1, ih fun i => (h i).2⟩
  | lam _ b ih => intro h; rw [merge_lam]; exact ih h
  | row l hl f hf iha ihr =>
    intro h; rw [merge_look φ hl hf]
    exact below_insert.mpr ⟨iha fun i => below_look (h i) (fld_eq (hf i)), ihr fun i => below_without (h i)⟩
  | differ f hd => intro h; rw [merge_differ φ hd]; exact hφ f h

/-- An overlay asks only about types of the same scope. -/
theorem merge_congr {φ φ' : (I → Ty) → Ty} {K : List Kind}
    (H : ∀ f k, k.In L → (∀ i, (f i).WF K k) → Differ L f → φ' f = φ f) (f : I → Ty) :
    ∀ k, k.In L → (∀ i, (f i).WF K k) → merge L φ' f = merge L φ f := by
  induction f using family_induct (L := L) with
  | x_1 => infer_instance
  | atom c hc => intros; rw [merge_atom _ hc, merge_atom _ hc]
  | arr a b iha ihb =>
    intro k hk h; rw [merge_arr, merge_arr]
    cases k with
    | ty => rw [iha .ty (by simp [Kind.In]) fun i => (h i).1, ihb .ty (by simp [Kind.In]) fun i => (h i).2]
    | row _ | con _ => exact (h pick).elim
  | typ a ih =>
    intro k hk h; rw [merge_typ, merge_typ]
    cases k with
    | ty => rw [ih .ty (by simp [Kind.In]) h]
    | row _ | con _ => exact (h pick).elim
  | rcd a ih =>
    intro k hk h; rw [merge_rcd, merge_rcd]
    cases k with
    | ty => rw [ih (.row []) (by simp [Kind.In]) h]
    | row _ | con _ => exact (h pick).elim
  | app c a ih =>
    intro k hk h; rw [merge_app, merge_app]
    cases k with
    | ty => rw [ih .ty (by simp [Kind.In]) fun i => (h i).2]
    | row _ | con _ => exact (h pick).elim
  | lam _ b _ => intro k hk h; cases k <;> first | exact hk.elim | exact (h pick).elim
  | row l hl f hf iha ihr =>
    intro k hk h; rw [merge_look _ hl hf, merge_look _ hl hf]
    obtain ⟨ls, rfl⟩ := kind_of_look (h pick) (hf pick)
    have hw := fun i => WF_look (h i) (fld_eq (hf i))
    rw [iha .ty (by simp [Kind.In]) fun i => (hw i).2.1, ihr (.row (l :: ls)) ?_ fun i => (hw i).2.2]
    intro l' h'; rcases List.mem_cons.mp h' with rfl | h'
    · exact hl
    · exact hk l' h'
  | differ f hd => intro k hk h; rw [merge_differ _ hd, merge_differ _ hd]; exact H f k hk h hd

/-- The same overlays for types over `K`. -/
def Agree (L : List String) (K : List Kind) (φ φ' : (I → Ty) → Ty) : Prop :=
  ∀ f k, k.In L → (∀ i, (f i).WF K k) → merge L φ' f = merge L φ f

theorem Agree.refl (K : List Kind) (φ : (I → Ty) → Ty) : Agree L K φ φ := fun _ _ _ _ => rfl

theorem Agree.trans {K : List Kind} {ms : List Kind} {φ φ' φ'' : (I → Ty) → Ty} (h : Agree L K φ φ') (h' : Agree L (K ++ ms) φ' φ'') : Agree L K φ φ'' :=
  fun f k hk hf => (h' f k hk fun i => (hf i).weaken ms).trans (h f k hk hf)

theorem Agree.ty {K : List Kind} {φ φ' : (I → Ty) → Ty} (h : Agree L K φ φ') {f : I → Ty} (hf : ∀ i, (f i).WF K .ty) : merge L φ' f = merge L φ f :=
  h f .ty (by simp [Kind.In]) hf

theorem Valid.prefix {φ : (I → Ty) → Ty} {K ms : List Kind} (h : Valid L φ (K ++ ms) b) (hb : b ≤ K.length) : Valid L φ K b where
  base := hb
  wf f k hk hf := (h.wf f k hk fun i => (hf i).weaken ms).strengthen (h.below f _ hb fun i => below_of_WF (hf i))
  below := h.below

theorem Valid.ty {φ : (I → Ty) → Ty} {K : List Kind} (h : Valid L φ K b) {f : I → Ty} (hf : ∀ i, (f i).WF K .ty) : (merge L φ f).WF K .ty :=
  merge_WF h f .ty (by simp [Kind.In]) hf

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
theorem merge_proj {K : List Kind} (i : I) (f : I → Ty) : ∀ k o, (∀ i, (f i).WF K k o) → merge L (fun f => f i) f = f i := by
  induction f using family_induct (L := L) with
  | x_1 => infer_instance
  | atom c hc => intro k _ _; rw [merge_atom _ hc]
  | arr a b iha ihb =>
    intro k o h; rw [merge_arr]
    cases k with
    | ty => rw [iha .ty o fun i => (h i).1, ihb .ty o fun i => (h i).2]
    | row _ | con _ => exact (h pick).elim
  | typ a ih =>
    intro k o h; rw [merge_typ]
    cases k with
    | ty => rw [ih .ty o h]
    | row _ | con _ => exact (h pick).elim
  | rcd a ih =>
    intro k o h; rw [merge_rcd]
    cases k with
    | ty => rw [ih (.row []) o h]
    | row _ | con _ => exact (h pick).elim
  | app c a ih =>
    intro k o h; rw [merge_app]
    cases k with
    | ty => rw [ih .ty o fun i => (h i).2]
    | row _ | con _ => exact (h pick).elim
  | lam m b ih =>
    intro k o h; rw [merge_lam]
    cases k with
    | con _ => rw [ih .ty (some m) fun i => (h i).2]
    | row _ | ty => exact (h pick).elim
  | row l hl f hf iha ihr =>
    intro k o h; rw [merge_look _ hl hf]
    obtain ⟨ls, rfl⟩ := kind_of_look (h pick) (hf pick)
    have hw := fun i => WF_look (h i) (fld_eq (hf i))
    rw [iha .ty o fun i => (hw i).2.1, ihr (.row (l :: ls)) o fun i => (hw i).2.2, insert_look_without (h i) (fld_eq (hf i))]
  | differ f hd => intro k _ _; rw [merge_differ _ hd]

/-! ## Bodies of type constructors

A family of bodies has the parameters `bv m i` in the same places: where the members differ, they do not mention them. Then applying the members and overlaying is
overlaying and applying (`merge_inst`). -/

/-- Where the members differ, they do not mention the parameters. `p` is as in `Ty.WF`. -/
inductive Uni (L : List String) (K : List Kind) (p : Option Nat) : (I → Ty) → Kind → Prop where
  | atom (c : Ty) (k : Kind) : Atom c → k.In L → c.WF K k p → Uni L K p (fun _ => c) k
  | arr (a b : I → Ty) : Uni L K p a .ty → Uni L K p b .ty → Uni L K p (fun i => .arr (a i) (b i)) .ty
  | typ (a : I → Ty) : Uni L K p a .ty → Uni L K p (fun i => .typ (a i)) .ty
  | rcd (a : I → Ty) : Uni L K p a (.row []) → Uni L K p (fun i => .rcd (a i)) .ty
  | app (c : Nat) (a : I → Ty) : (∀ i, Takes K c (a i)) → Uni L K p a .ty → Uni L K p (fun i => .app c (a i)) .ty
  | row (l : String) (r a : I → Ty) (ls : List String) : l ∈ L → l ∉ ls → Uni L K p r (.row (l :: ls)) → Uni L K p a .ty →
      Uni L K p (fun i => (r i).insert l (a i)) (.row ls)
  | differ (f : I → Ty) (k : Kind) : Differ L f → k.In L → (∀ i, (f i).WF K k) → Uni L K p f k

theorem in_cons {l : String} {ls : List String} (hl : l ∈ L) (h : (Kind.row ls).In L) : (Kind.row (l :: ls)).In L := by
  intro l' h'; rcases List.mem_cons.mp h' with rfl | h'
  · exact hl
  · exact h l' h'

/-- Types without parameters -/
theorem Uni.closed {K : List Kind} {p : Option Nat} (f : I → Ty) : ∀ k, k.In L → (∀ i, (f i).WF K k) → Uni L K p f k := by
  induction f using family_induct (L := L) with
  | x_1 => infer_instance
  | atom c hc => intro k hk h; exact .atom c k hc hk (h pick).relax
  | arr a b iha ihb =>
    intro k hk h
    cases k with
    | ty => exact .arr _ _ (iha .ty trivial fun i => (h i).1) (ihb .ty trivial fun i => (h i).2)
    | row _ | con _ => exact (h pick).elim
  | typ a ih =>
    intro k hk h
    cases k with
    | ty => exact .typ _ (ih .ty trivial h)
    | row _ | con _ => exact (h pick).elim
  | rcd a ih =>
    intro k hk h
    cases k with
    | ty => exact .rcd _ (ih (.row []) (by simp [Kind.In]) h)
    | row _ | con _ => exact (h pick).elim
  | app c a ih =>
    intro k hk h
    cases k with
    | ty => exact .app _ _ (fun i => (h i).1) (ih .ty trivial fun i => (h i).2)
    | row _ | con _ => exact (h pick).elim
  | lam _ b _ => intro k hk h; cases k <;> first | exact hk.elim | exact (h pick).elim
  | row l hl f hf iha ihr =>
    intro k hk h
    obtain ⟨ls, rfl⟩ := kind_of_look (h pick) (hf pick)
    have hw := fun i => WF_look (h i) (fld_eq (hf i))
    rw [show f = fun i => ((f i).without [l]).insert l (fld l (f i)) from funext fun i => (insert_look_without (h i) (fld_eq (hf i))).symm]
    exact .row _ _ _ _ hl (hw pick).1 (ihr _ (in_cons hl hk) fun i => (hw i).2.2) (iha .ty trivial fun i => (hw i).2.1)
  | differ f hd => intro k hk h; exact .differ f k hd hk h

theorem Uni.kind {K : List Kind} {p : Option Nat} {f : I → Ty} {k : Kind} (h : Uni L K p f k) : k.In L := by
  induction h with
  | atom _ _ _ h _ | differ _ _ _ h _ => exact h
  | row l _ _ ls _ _ _ _ ih _ => exact fun l' h => ih l' (List.mem_cons_of_mem _ h)
  | _ => trivial

theorem Uni.wf {K : List Kind} {p : Option Nat} {f : I → Ty} {k : Kind} (h : Uni L K p f k) (i : I) : (f i).WF K k p := by
  induction h with
  | atom _ _ _ _ h => exact h
  | arr _ _ _ _ iha ihb => exact ⟨iha, ihb⟩
  | typ _ _ ih | rcd _ _ ih => exact ih
  | app _ _ hc _ ih => exact ⟨hc i, ih⟩
  | row _ _ _ _ _ hl _ _ ihr iha => exact WF_insert hl iha ihr
  | differ _ _ _ _ h => exact (h i).relax

theorem Uni.weaken {K : List Kind} {p : Option Nat} (ms : List Kind) {f : I → Ty} {k : Kind} (h : Uni L K p f k) : Uni L (K ++ ms) p f k := by
  induction h with
  | atom c k hc hk h => exact .atom c k hc hk (h.weaken ms)
  | arr _ _ _ _ iha ihb => exact .arr _ _ iha ihb
  | typ _ _ ih => exact .typ _ ih
  | rcd _ _ ih => exact .rcd _ ih
  | app _ _ hc _ ih => exact .app _ _ (fun i => (hc i).imp (fun _ h => by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]) fun _ h => h) ih
  | row _ _ _ _ hl hl' _ _ ihr iha => exact .row _ _ _ _ hl hl' ihr iha
  | differ _ _ hd hk h => exact .differ _ _ hd hk fun i => (h i).weaken ms

theorem Uni.arr_inv {K : List Kind} {p : Option Nat} {f : I → Ty} {k : Kind} (h : Uni L K p f k) : ∀ {a b : I → Ty}, (∀ i, f i = .arr (a i) (b i)) → Uni L K p a .ty ∧ Uni L K p b .ty := by
  induction h with
  | atom c _ hc => intro a b e; rw [show c = _ from e pick] at hc; exact hc.elim
  | arr a' b' ha hb =>
    intro a b e
    obtain rfl : a' = a := funext fun i => (Ty.arr.inj (e i)).1
    obtain rfl : b' = b := funext fun i => (Ty.arr.inj (e i)).2
    exact ⟨ha, hb⟩
  | typ | rcd | app => intro a b e; have := e pick; cases this
  | row l r a' ls hl hl' hr =>
    intro a b e; have h₁ := look_insert (a := a' pick) (look_of_WF (hr.wf pick) List.mem_cons_self); rw [show (r pick).insert l (a' pick) = _ from e pick] at h₁; cases h₁
  | differ f k hd => intro a b e; exact absurd (fun i => ⟨a i, b i, e i⟩) hd.2.1

/-- The arguments one by one -/
theorem Uni.nth {K : List Kind} {p : Option Nat} : ∀ {m j : Nat} {a : I → Ty}, Uni L K p a .ty → (∀ i, (a i).Shape m) → Uni L K p (fun i => (a i).nth m j) .ty
  | 0, _, _, h, _ => by simp only [nth_zero]; exact h
  | m + 1, j, a, h, hs => by
    have ha : ∀ i, ∃ b c, a i = .arr b c := fun i => by have := hs i; cases hi : a i <;> first | exact ⟨_, _, rfl⟩ | (rw [hi] at this; exact this.elim)
    obtain ⟨b, c, e⟩ : ∃ b c : I → Ty, a = fun i => .arr (b i) (c i) := ⟨fun i => dom (a i), fun i => cod (a i), funext fun i => by obtain ⟨_, _, h⟩ := ha i; simp only [h, dom, cod]⟩
    have h' := h.arr_inv (congrFun e)
    subst e
    cases j with
    | zero => exact h'.1
    | succ j => exact Uni.nth (m := m) h'.2 hs

theorem Uni.inst {K : List Kind} {p : Nat} {q : Option Nat} {f a : I → Ty} {k : Kind} (h : Uni L K (some p) f k) (ha : Uni L K q a .ty) (hs : ∀ i, (a i).Shape p) : Uni L K q (fun i => (f i).inst (a i)) k := by
  induction h with
  | atom c k hc hk h =>
    cases c with
    | bv m j => cases k with
      | ty => obtain ⟨h, _⟩ := h; cases h; exact ha.nth hs
      | row _ | con _ => exact h.elim
    | int | bool | nil | con => exact .atom _ _ trivial hk (by cases k <;> exact h)
    | _ => exact hc.elim
  | arr _ _ _ _ iha ihb => exact .arr _ _ iha ihb
  | typ _ _ ih => exact .typ _ ih
  | rcd _ _ ih => exact .rcd _ ih
  | app _ _ hc _ ih => exact .app _ _ (fun i => (hc i).imp (fun _ h => h) fun _ => shape_inst _) ih
  | row l r a' ls hl hl' hr _ ihr iha => 
    rw [show (fun i => ((r i).insert l (a' i)).inst (a i)) = fun i => ((r i).inst (a i)).insert l ((a' i).inst (a i)) from
      funext fun i => inst_insert (hr.wf i)]
    exact .row _ _ _ _ hl hl' ihr iha
  | differ f k hd hk hf =>
    rw [show (fun i => (f i).inst (a i)) = f from funext fun i => inst_closed (hf i)]; exact .differ f k hd hk hf

theorem merge_uni {φ : (I → Ty) → Ty} {K : List Kind} {p : Option Nat} (hφ : Valid L φ K b) {f : I → Ty} {k : Kind} (h : Uni L K p f k) : (merge L φ f).WF K k p := by
  induction h with
  | atom c _ hc _ h => rw [merge_atom φ hc]; exact h
  | arr _ _ _ _ iha ihb => rw [merge_arr]; exact ⟨iha, ihb⟩
  | typ _ _ ih => rw [merge_typ]; exact ih
  | rcd _ _ ih => rw [merge_rcd]; exact ih
  | app _ _ hc _ ih => rw [merge_app]; exact ⟨Takes.merge (fun _ _ h => h) hc, ih⟩
  | row _ _ _ _ hl hl' hr _ ihr iha =>
    rw [merge_insert φ hl fun i => look_of_WF (hr.wf i) List.mem_cons_self]; exact WF_insert hl' iha ihr
  | differ f k _ hk h => exact (merge_WF hφ f k hk h).relax

theorem merge_uni₂ {φ : (I → Ty) → Ty} {K K₂ : List Kind} {p : Option Nat} (hφ : ∀ f k, k.In L → (∀ i, (f i).WF K k) → (φ f).WF K₂ k)
    (hatom : ∀ c k, Atom c → k.In L → c.WF K k p → c.WF K₂ k p) (happ : ∀ (c m : Nat), K[c]? = some (.con m) → K₂[c]? = some (.con m))
    {f : I → Ty} {k : Kind} (h : Uni L K p f k) : (merge L φ f).WF K₂ k p := by
  induction h with
  | atom c _ hc hk h => rw [merge_atom φ hc]; exact hatom _ _ hc hk h
  | arr _ _ _ _ iha ihb => rw [merge_arr]; exact ⟨iha, ihb⟩
  | typ _ _ ih => rw [merge_typ]; exact ih
  | rcd _ _ ih => rw [merge_rcd]; exact ih
  | app _ _ hc _ ih => rw [merge_app]; exact ⟨Takes.merge happ hc, ih⟩
  | row _ _ _ _ hl hl' hr _ ihr iha =>
    rw [merge_insert φ hl fun i => look_of_WF (hr.wf i) List.mem_cons_self]; exact WF_insert hl' iha ihr
  | differ f k hd hk h => rw [merge_differ φ hd]; exact (hφ f k hk h).relax

/-- **Applying the members and overlaying is overlaying and applying.** -/
theorem merge_inst {φ : (I → Ty) → Ty} {K : List Kind} (hφ : Valid L φ K b) {p : Nat} {f a : I → Ty} {k : Kind} (h : Uni L K (some p) f k) {q : Option Nat} (ha : Uni L K q a .ty) (hs : ∀ i, (a i).Shape p) :
    merge L φ (fun i => (f i).inst (a i)) = (merge L φ f).inst (merge L φ a) := by
  induction h with
  | atom c _ hc =>
    rw [merge_atom φ hc]
    cases c with
    | bv m j => rename_i h; have : m = p := by cases (inferInstance : Decidable True) <;> (rename_i k _ _; cases k <;> first | (obtain ⟨h, _⟩ := h; cases h; rfl) | exact h.elim)
                subst this; exact merge_nth φ hs
    | int | bool | nil | con => exact merge_atom φ trivial
    | _ => exact hc.elim
  | arr a b _ _ iha ihb => simp only [Ty.inst, merge_arr, iha, ihb]
  | typ a _ ih => simp only [Ty.inst, merge_typ, ih]
  | rcd a _ ih => simp only [Ty.inst, merge_rcd, ih]
  | app c a _ _ ih => simp only [Ty.inst, merge_app, ih]
  | row l r a' ls hl hl' hr _ ihr iha =>
    rw [show (fun i => ((r i).insert l (a' i)).inst (a i)) = fun i => ((r i).inst (a i)).insert l ((a' i).inst (a i)) from
      funext fun i => inst_insert (hr.wf i), merge_insert φ hl fun i => look_of_WF ((hr.inst ha hs).wf i) List.mem_cons_self,
      merge_insert φ hl fun i => look_of_WF (hr.wf i) List.mem_cons_self, inst_insert (merge_uni hφ hr), ihr, iha]
  | differ f k _ hk hf =>
    rw [show (fun i => (f i).inst (a i)) = f from funext fun i => inst_closed (hf i), inst_closed (merge_WF hφ f k hk hf)]

theorem merge_uni_agree {φ φ' : (I → Ty) → Ty} {K : List Kind} {p : Option Nat} (ha : Agree L K φ φ') {f : I → Ty} {k : Kind} (h : Uni L K p f k) : merge L φ' f = merge L φ f := by
  induction h with
  | atom c _ hc => rw [merge_atom _ hc, merge_atom _ hc]
  | arr _ _ _ _ iha ihb => rw [merge_arr, merge_arr, iha, ihb]
  | typ _ _ ih => rw [merge_typ, merge_typ, ih]
  | rcd _ _ ih => rw [merge_rcd, merge_rcd, ih]
  | app _ _ _ _ ih => rw [merge_app, merge_app, ih]
  | row _ _ _ _ hl _ hr _ ihr iha =>
    have hn := fun i => look_of_WF (hr.wf i) List.mem_cons_self
    rw [merge_insert _ hl hn, merge_insert _ hl hn, ihr, iha]
  | differ f k _ hk h => exact ha f k hk h

namespace Ty

/-- Mentions a parameter -/
def Uses : Ty → Prop
  | .bv _ _ => True
  | .arr a b => a.Uses ∨ b.Uses
  | .typ a | .rcd a | .app _ a => a.Uses
  | .cons _ a r => a.Uses ∨ r.Uses
  | _ => False

theorem WF.not_uses {K : List Kind} : ∀ {t : Ty} {k : Kind}, t.WF K k → ¬ t.Uses
  | .arr _ _, .ty, h, h' => h'.elim h.1.not_uses h.2.not_uses
  | .cons _ _ _, .row _, h, h' => h'.elim h.2.1.not_uses h.2.2.1.not_uses
  | .typ a, .ty, h, h' => WF.not_uses (t := a) (k := .ty) h h'
  | .rcd a, .ty, h, h' => WF.not_uses (t := a) (k := .row []) h h'
  | .app _ _, .ty, h, h' => h.2.not_uses h'
  | .bv _ _, .ty, h, _ => by cases h.1
  | .int, _, _, h | .bool, _, _, h | .nil, _, _, h | .con _, _, _, h | .lam _ _, _, _, h => h

theorem WF.tighten {K : List Kind} {o : Option Nat} : ∀ {t : Ty} {k : Kind}, t.WF K k o → ¬ t.Uses → t.WF K k
  | .int, .ty, _, _ | .bool, .ty, _, _ | .nil, .row _, _, _ => trivial
  | .con _, .ty, h, _ | .con _, .row _, h, _ | .con _, .con _, h, _ => h
  | .arr _ _, .ty, h, h' => ⟨h.1.tighten fun h => h' (.inl h), h.2.tighten fun h => h' (.inr h)⟩
  | .typ a, .ty, h, h' => WF.tighten (t := a) (k := .ty) h h'
  | .rcd a, .ty, h, h' => WF.tighten (t := a) (k := .row []) h h'
  | .cons _ _ _, .row _, h, h' => ⟨h.1, h.2.1.tighten fun h => h' (.inl h), h.2.2.1.tighten fun h => h' (.inr h), h.2.2.2⟩
  | .app _ _, .ty, h, h' => ⟨h.1, h.2.tighten h'⟩
  | .lam _ _, .con _, h, _ => h
  | .bv _ _, .ty, _, h => absurd trivial h

end Ty

/-- Whether bodies are uniform does not depend on the scope. -/
theorem Uni.scope {K₀ K : List Kind} {p : Option Nat} {f : I → Ty} {k : Kind} (h : Uni L K₀ p f k) : (∀ i, (f i).WF K k p) → Uni L K p f k := by
  induction h with
  | atom c k hc hk _ => exact fun h => .atom c k hc hk (h pick)
  | arr _ _ _ _ iha ihb => exact fun h => .arr _ _ (iha fun i => (h i).1) (ihb fun i => (h i).2)
  | typ _ _ ih => exact fun h => .typ _ (ih h)
  | rcd _ _ ih => exact fun h => .rcd _ (ih h)
  | app _ _ _ _ ih => exact fun h => .app _ _ (fun i => (h i).1) (ih fun i => (h i).2)
  | row _ _ _ _ hl hl' _ _ ihr iha =>
    intro h
    have hw := fun i => WF_of_insert (h i)
    exact .row _ _ _ _ hl hl' (ihr fun i => (hw i).2.2) (iha fun i => (hw i).2.1)
  | differ _ _ hd hk h₀ => exact fun h => .differ _ _ hd hk fun i => (h i).tighten (h₀ i).not_uses

/-- What the abstract types of a signature may stand for: one constant, a known constructor, or a type or a row -/
def Nice (L : List String) (K : List Kind) (f : I → Ty) : Prop :=
  (∃ c, ∀ i, f i = .con c) ∨ (∃ m b, (∀ i, f i = .lam m (b i)) ∧ Uni L K (some m) b .ty) ∨ ∃ k : Kind, k.In L ∧ ∀ i, (f i).WF K k

/-! ## Through the call of a functor -/

/-- Make room for `m` parameters after the first `k` constants: `λβ. u` is `u` with the new types renamed. -/
def lift (k m : Nat) (i : Nat) : Ty := if i < k then .con i else .con (i + m)

theorem lift_WF (K ps ns : List Kind) : ∀ i k, (K ++ ns)[i]? = some k → (lift K.length ps.length i).WF (K ++ ps ++ ns) k := by
  intro i k h
  have key : ∀ j, (K ++ ps ++ ns)[j]? = some k → (Ty.con j).WF (K ++ ps ++ ns) k := fun j hj => by
    cases k with
    | ty | con _ => exact hj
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
    | ty | con _ => exact hj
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

/-- What a functor is given for its constructors: known constructors, with bodies that agree on where the parameters are -/
def OwnUni (L : List String) (K ps : List Kind) (own : I → Nat → Ty) : Prop :=
  ∀ j m, ps[j]? = some (.con m) → ∃ b, (∀ i, own i j = .lam m (b i)) ∧ Uni L K (some m) b .ty

theorem OwnUni.none (h : ∀ (j : Nat) (k : Kind), ps[j]? = some k → k.In L) : OwnUni L K ps own := fun j _ hj => (h j _ hj).elim

private theorem con_param {c : Nat} (h₁ : ¬ c < K.length) (h₂ : c < K.length + ps.length) {k : Kind} (h : (K ++ ps ++ ns)[c]? = some k) : ps[c - K.length]? = some k := by
  rwa [List.append_assoc, List.getElem?_append_right (Nat.le_of_not_lt h₁), List.getElem?_append_left (by omega)] at h

private theorem con_new {c : Nat} (h₂ : ¬ c < K.length + ps.length) {k : Kind} (h : (K ++ ps ++ ns)[c]? = some k) : (K ++ ns)[c - ps.length]? = some k := by
  rw [List.getElem?_append_right (by simp; omega)] at h
  rw [List.getElem?_append_right (by omega), ← h]; congr 1; simp; omega

private theorem con_old {c : Nat} (h₁ : c < K.length) {k : Kind} (h : (K ++ ps ++ ns)[c]? = some k) : (K ++ ns)[c]? = some k := by
  rwa [List.getElem?_append_left h₁, ← List.getElem?_append_left (l₂ := ps ++ ns) h₁, ← List.append_assoc]

theorem Uni.fill (ho : ∀ i j k, ps[j]? = some k → (own i j).WF K k) (hu : OwnUni L K ps own) {p : Option Nat} {f : I → Ty} {k : Kind} (h : Uni L (K ++ ps ++ ns) p f k) :
    Uni L (K ++ ns) p (fun i => (f i).subst (fill K.length ps.length (own i))) k := by
  induction h with
  | atom c k hc hk h =>
    have hw : ∀ i, (c.subst (Principal.fill K.length ps.length (own i))).WF (K ++ ns) k p := fun i => subst_WF (fill_WF (ho i)) h
    cases c with
    | con c =>
      refine Uni.closed _ k hk fun i => ?_
      have h : (Ty.con c).WF (K ++ ps ++ ns) k := by cases k <;> exact h
      exact subst_WF (fill_WF (ho i)) h
    | int | bool | nil | bv _ _ => exact .atom _ _ trivial hk (hw pick)
    | _ => exact hc.elim
  | arr _ _ _ _ iha ihb => exact .arr _ _ iha ihb
  | typ _ _ ih => exact .typ _ ih
  | rcd _ _ ih => exact .rcd _ ih
  | app c a hc _ ih =>
    simp only [subst, Principal.fill]
    by_cases h₁ : c < K.length
    · simp only [h₁, ite_true, appTy]; exact .app _ _ (fun i => (hc i).imp (fun _ => con_old h₁) fun _ => shape_subst _) ih
    · by_cases h₂ : c < K.length + ps.length
      · obtain ⟨m, hm, _⟩ := hc pick
        have hs : ∀ i, (a i).Shape m := fun i => by obtain ⟨m', h, h'⟩ := hc i; rw [hm] at h; cases h; exact h'
        obtain ⟨b, hb, hu⟩ := hu _ _ (con_param h₁ h₂ hm)
        simp only [h₁, h₂, ite_true, ite_false, hb, appTy]
        exact (hu.weaken ns).inst ih fun i => shape_subst _ (hs i)
      · simp only [h₁, h₂, ite_false, appTy]; exact .app _ _ (fun i => (hc i).imp (fun _ => con_new h₂) fun _ => shape_subst _) ih
  | row l r a ls hl hl' hr _ ihr iha =>
    rw [show (fun i => ((r i).insert l (a i)).subst (Principal.fill K.length ps.length (own i))) =
      fun i => ((r i).subst (Principal.fill K.length ps.length (own i))).insert l ((a i).subst (Principal.fill K.length ps.length (own i))) from
        funext fun i => insert_subst _ (look_of_WF (hr.wf i) List.mem_cons_self)]
    exact .row _ _ _ _ hl hl' ihr iha
  | differ f k _ hk h => exact Uni.closed _ k hk fun i => subst_WF (fill_WF (ho i)) (h i)

/-- **An overlay of results is a result of an overlay**, also for the bodies of type constructors. -/
theorem merge_subst_uni (hb : b ≤ K.length) (hφ : Valid L φ (K ++ ns) b) (ho : ∀ i j k, ps[j]? = some k → (own i j).WF K k) (hu : OwnUni L K ps own)
    {own' : Nat → Ty} (ho' : ∀ j, j < ps.length → own' j = merge L φ fun i => own i j) {p : Option Nat} {f : I → Ty} {k : Kind} (h : Uni L (K ++ ps ++ ns) p f k) :
    merge L φ (fun i => (f i).subst (fill K.length ps.length (own i))) = (merge L (pull L K ps φ own) f).subst (fill K.length ps.length own') := by
  have hv := pull_valid (ps := ps) hb hφ ho
  induction h with
  | atom c _ hc =>
    rw [merge_atom _ hc]
    cases c with
    | con c =>
      simp only [subst, fill]
      by_cases h₁ : c < K.length
      · simp only [h₁, ite_true]; exact merge_atom φ trivial
      · by_cases h₂ : c < K.length + ps.length
        · simp only [h₁, h₂, ite_true, ite_false]; exact (ho' _ (by omega)).symm
        · simp only [h₁, h₂, ite_false]; exact merge_atom φ trivial
    | int | bool | nil | bv _ _ => exact merge_atom φ trivial
    | _ => exact hc.elim
  | arr a b _ _ iha ihb => simp only [subst, merge_arr, iha, ihb]
  | typ a _ ih => simp only [subst, merge_typ, ih]
  | rcd a _ ih => simp only [subst, merge_rcd, ih]
  | app c a hc ha ih =>
    simp only [subst, merge_app, fill]
    by_cases h₁ : c < K.length
    · simp only [h₁, ite_true, appTy, merge_app, ← ih]
    · by_cases h₂ : c < K.length + ps.length
      · obtain ⟨m, hm, _⟩ := hc pick
        have hs : ∀ i, (a i).Shape m := fun i => by obtain ⟨m', h, h'⟩ := hc i; rw [hm] at h; cases h; exact h'
        obtain ⟨b, hb, hu'⟩ := hu _ _ (con_param h₁ h₂ hm)
        simp only [h₁, h₂, ite_true, ite_false, ho' (c - K.length) (by omega), hb, merge_lam, appTy, ← ih]
        exact merge_inst hφ (hu'.weaken ns) (ha.fill ho hu) fun i => shape_subst _ (hs i)
      · simp only [h₁, h₂, ite_false, appTy, merge_app, ← ih]
  | row l r a ls hl hl' hr _ ihr iha =>
    rw [show (fun i => ((r i).insert l (a i)).subst (fill K.length ps.length (own i))) =
        fun i => ((r i).subst (fill K.length ps.length (own i))).insert l ((a i).subst (fill K.length ps.length (own i))) from
          funext fun i => insert_subst _ (look_of_WF (hr.wf i) List.mem_cons_self),
      merge_insert φ hl fun i => look_of_WF ((hr.fill ho hu).wf i) List.mem_cons_self,
      merge_insert _ hl fun i => look_of_WF (hr.wf i) List.mem_cons_self, insert_subst _ (look_of_WF (merge_uni hv hr) List.mem_cons_self), ihr, iha]
  | differ f k hd hk h =>
    rw [merge_differ _ hd, pull, subst_subst_id (lift_WF K ps ns) (fun i _ => fill_lift K ps ns own' i)
      (merge_WF hφ _ k hk fun i => subst_WF (fill_WF (ho i)) (h i))]

theorem merge_subst (hb : b ≤ K.length) (hφ : Valid L φ (K ++ ns) b) (ho : ∀ i j k, ps[j]? = some k → (own i j).WF K k) (hu : OwnUni L K ps own)
    {own' : Nat → Ty} (ho' : ∀ j, j < ps.length → own' j = merge L φ fun i => own i j) (b : I → Ty) (k : Kind) (hk : k.In L)
    (h : ∀ i, (b i).WF (K ++ ps ++ ns) k) :
      merge L φ (fun i => (b i).subst (fill K.length ps.length (own i))) = (merge L (pull L K ps φ own) b).subst (fill K.length ps.length own') :=
  merge_subst_uni hb hφ ho hu ho' (Uni.closed (p := none) b k hk h)

end

end OneML.Principal
