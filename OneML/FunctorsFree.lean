import OneML.FunctorsStable

/-!
# Signatures without definitions (`docs/inference.md`)

A functor stands for its definition, in the rules. Here everything that a program stands for gets a description without any program in it (`DenS`), also if functors return functors:
`free_signature`. A call by such a signature gives the same results as typing the body again, and these results are described in the same way: `Rep.call`.
-/

namespace OneML.Principal

open Ty

/-- What a signature says about an unknown: it is a type (of a kind), or it is open. -/
inductive Known where
  | is (κ : Kind) (t : Ty)
  | opn (n : Nat) (κ : Kind)

/-- What an expression stands for, without definitions -/
inductive DenS where
  | sm (t : Ty)
  | mod (r : Ty) (big : DenS)
  /-- `(X : s) → res`, where `V` gives the types of the names in `s`, `us` tells about the unknowns of `res`, and the constants of `res` are the parameters and the new types `news`. -/
  | fct (s : SigF) (V : List (Option Ty)) (us : List Known) (news : List Kind) (res : DenS)
  | nil
  | field (l : String) (d big : DenS)

def Known.kind : Known → Kind
  | .is κ _ | .opn _ κ => κ

def Known.map (f : Ty → Ty) : Known → Known
  | .is κ t => .is κ (f t)
  | .opn n κ => .opn n κ

namespace DenS

/-- Change the types. The result of a functor has its own constants and unknowns; the outer ones occur in `V` and `us` only. -/
def map (f : Ty → Ty) : DenS → DenS
  | sm t => sm (f t)
  | mod r b => mod (f r) (b.map f)
  | fct s V us n res => fct s (V.map (Option.map f)) (us.map (Known.map f)) n res
  | nil => nil
  | field l d b => field l (d.map f) (b.map f)

/-- All types satisfy `P`. -/
def All (P : Ty → Kind → Prop) : DenS → Prop
  | sm t => P t .ty
  | mod r b => (∃ ls, P r (.row ls)) ∧ b.All P
  | fct _ V us _ _ => (∀ t, some t ∈ V → P t .ty) ∧ ∀ κ t, Known.is κ t ∈ us → P t κ
  | nil => True
  | field _ d b => d.All P ∧ b.All P

theorem map_map (f g : Ty → Ty) : ∀ D : DenS, (D.map f).map g = D.map fun t => g (f t)
  | sm _ | nil => rfl
  | mod _ b => by simp [map, map_map f g b]
  | field _ d b => by simp [map, map_map f g d, map_map f g b]
  | fct _ V us _ _ => by
    simp only [map, List.map_map]
    congr 1
    · exact List.map_congr_left fun o _ => by cases o <;> rfl
    · exact List.map_congr_left fun u _ => by cases u <;> rfl

theorem map_congr {f g : Ty → Ty} {P : Ty → Kind → Prop} (h : ∀ t κ, P t κ → f t = g t) : ∀ {D : DenS}, D.All P → D.map f = D.map g
  | sm _, hD => by simp only [map]; rw [h _ _ hD]
  | nil, _ => rfl
  | mod _ b, hD => by obtain ⟨⟨_, h₁⟩, h₂⟩ := hD; simp only [map]; rw [h _ _ h₁, map_congr h h₂]
  | field _ d b, hD => by simp only [map]; rw [map_congr h hD.1, map_congr h hD.2]
  | fct _ V us _ _, hD => by
    simp only [map]
    congr 1
    · exact List.map_congr_left fun o ho => by cases o with | none => rfl | some t => exact congrArg some (h _ _ (hD.1 t ho))
    · exact List.map_congr_left fun u hu => by cases u with | opn _ _ => rfl | is κ t => simp only [Known.map]; rw [h _ _ (hD.2 κ t hu)]

theorem map_id {f : Ty → Ty} {P : Ty → Kind → Prop} (h : ∀ t κ, P t κ → f t = t) {D : DenS} (hD : D.All P) : D.map f = D := by
  rw [map_congr (g := id) h hD]
  clear hD
  induction D with
  | sm _ | nil => rfl
  | mod _ _ ih => simp [map, ih]
  | field _ _ _ ih ih' => simp [map, ih, ih']
  | fct _ V us _ _ _ =>
    simp only [map]
    congr 1
    · conv => rhs; rw [← List.map_id V]
      exact List.map_congr_left fun o _ => by cases o <;> rfl
    · conv => rhs; rw [← List.map_id us]
      exact List.map_congr_left fun u _ => by cases u <;> rfl

theorem all_map {f : Ty → Ty} {P Q : Ty → Kind → Prop} (h : ∀ t κ, P t κ → Q (f t) κ) : ∀ {D : DenS}, D.All P → (D.map f).All Q
  | sm _, hD => h _ _ hD
  | nil, _ => trivial
  | mod _ _, hD => ⟨hD.1.imp fun _ => h _ _, all_map h hD.2⟩
  | field _ _ _, hD => ⟨all_map h hD.1, all_map h hD.2⟩
  | fct _ V us _ _, hD => by
    refine ⟨fun t ht => ?_, fun κ t ht => ?_⟩
    · obtain ⟨o, ho, e⟩ := List.mem_map.mp ht
      cases o with
      | none => cases e
      | some t' => cases e; exact h _ _ (hD.1 t' ho)
    · obtain ⟨u, hu, e⟩ := List.mem_map.mp ht
      cases u with
      | opn _ _ => cases e
      | is κ' t' => cases e; exact h _ _ (hD.2 _ t' hu)

theorem All.imp {P Q : Ty → Kind → Prop} (h : ∀ t κ, P t κ → Q t κ) : ∀ {D : DenS}, D.All P → D.All Q
  | sm _, hD => h _ _ hD
  | nil, _ => trivial
  | mod _ _, hD => ⟨hD.1.imp fun _ => h _ _, All.imp h hD.2⟩
  | field _ _ _, hD => ⟨All.imp h hD.1, All.imp h hD.2⟩
  | fct _ _ _ _ _, hD => ⟨fun t ht => h _ _ (hD.1 t ht), fun κ t ht => h _ _ (hD.2 κ t ht)⟩

abbrev WF (K : List Kind) (D : DenS) : Prop := D.All fun t κ => t.WF K κ

/-- The result for a choice `f`, in a scope of length `k` -/
def at_ (k : Nat) (D : DenS) (f : Nat → Ty) : DenS := D.map fun t => (t.subst (lift 0 k)).fillIn f

end DenS

/-! ## Choices -/

/-- `f` is a choice for the unknowns. -/
def FillsS (us : List Known) (K₂ ps ns : List Kind) (f : Nat → Ty) : Prop :=
  (∀ j κ t, us[j]? = some (.is κ t) → f j = t) ∧ (∀ j n κ, us[j]? = some (.opn n κ) → (f j).WF (K₂ ++ ps ++ ns) κ ∧ (f j).Below (K₂.length + n)) ∧ ∀ j, us.length ≤ j → f j = .nil

/-- The unknowns as constants, after `p` others -/
def gen (p c : Nat) (j : Nat) : Ty := if j < c then .con (p + j) else .nil

/-- The first `p` constants move to `k`, and `f` gives the others. -/
def fit (p k : Nat) (f : Nat → Ty) (i : Nat) : Ty := if i < p then .con (i + k) else f (i - p)

theorem fillIn_insert {f : Nat → Ty} {l : String} {a : Ty} : ∀ {r : Ty}, r.look l = none → (r.insert l a).fillIn f = (r.fillIn f).insert l (a.fillIn f)
  | .cons m c r, h => by
    by_cases e : l = m
    · subst e; simp [look] at h
    · by_cases h' : l < m
      · simp [Ty.insert, h', fillIn]
      · simp only [Ty.insert, h', ite_false, fillIn]
        rw [fillIn_insert (by simpa [look, e] using h), insert_comm e]
  | .int, _ | .bool, _ | .con _, _ | .unk _, _ | .arr _ _, _ | .typ _, _ | .rcd _, _ | .nil, _ | .app _ _, _ | .lam _ _, _ | .bv _ _, _ => rfl

theorem look_fill_isSome {f : Nat → Ty} {l : String} : ∀ {r : Ty}, (r.look l).isSome → ((r.fillIn f).look l).isSome
  | .cons m c r, h => by
    by_cases e : l = m
    · subst e; exact look_insert_isSome _ _ _
    · simp only [fillIn]; rw [look_insert_ne e]; exact look_fill_isSome (by simpa [look, e] using h)

/-- Every choice comes from the general one. -/
theorem fill_fit {p k c : Nat} {f : Nat → Ty} {M : List Kind} (hf : ∀ j, c ≤ j → f j = .nil) : ∀ {x : Ty} {κ : Kind} {o : Option Nat}, (x.fillIn (gen p c)).WF M κ o → x.Cs (· < p) →
    (x.fillIn (gen p c)).subst (fit p k f) = (x.subst (lift 0 k)).fillIn f
  | .int, _, _, _, _ | .bool, _, _, _, _ | .nil, _, _, _, _ | .bv _ _, _, _, _, _ => rfl
  | .con i, _, _, _, h => by simp only [fillIn, Ty.subst, fit, lift, show i < p from h, ite_true, Nat.not_lt_zero, ite_false]
  | .unk j, _, _, _, _ => by
    simp only [fillIn, Ty.subst, gen]
    split
    · simp only [Ty.subst, fit, show ¬ p + j < p by omega, ite_false]; congr 1; omega
    · next h => rw [hf j (by omega)]; rfl
  | .arr _ _, .ty, _, h, h' => by simp only [fillIn, Ty.subst]; rw [fill_fit hf h.1 h'.1, fill_fit hf h.2 h'.2]
  | .typ a, .ty, _, h, h' => by simp only [fillIn, Ty.subst]; rw [fill_fit (x := a) hf h h']
  | .rcd a, .ty, _, h, h' => by simp only [fillIn, Ty.subst]; rw [fill_fit (x := a) hf h h']
  | .app c a, .ty, _, h, h' => by simp only [fillIn, Ty.subst, fit, lift, show c < p from h'.1, ite_true, Nat.not_lt_zero, ite_false, appTy]; rw [fill_fit (x := a) hf h.2 h'.2]
  | .lam _ a, .con _, _, h, h' => by simp only [fillIn, Ty.subst]; rw [fill_fit (x := a) hf h.2 h']
  | .cons l a r, κ, o, h, h' => by
    cases κ with
    | ty | con _ =>
      exfalso
      have := look_insert_isSome l (a.fillIn (gen p c)) (r.fillIn (gen p c))
      simp only [fillIn] at h
      generalize (r.fillIn (gen p c)).insert l (a.fillIn (gen p c)) = z at h this
      cases z <;> first | (simp [look] at this; done) | exact h
    | row ls =>
      have hw := WF_of_insert (show ((r.fillIn (gen p c)).insert l (a.fillIn (gen p c))).WF M (.row ls) o from h)
      have h₀ := look_of_WF hw.2.2 List.mem_cons_self
      have h₁ : r.look l = none := by
        cases e : r.look l with
        | none => rfl
        | some _ => have := look_fill_isSome (f := gen p c) (by rw [e]; rfl : (r.look l).isSome); rw [h₀] at this; cases this
      simp only [fillIn, Ty.subst]
      rw [insert_subst _ h₀, fill_fit hf hw.2.1 h'.1, fill_fit hf hw.2.2 h'.2, fillIn_insert (r := r.subst (lift 0 k)) (by
        rw [show lift 0 k = ren (fun i => i + k) from funext fun i => by simp [lift, ren]]; exact look_ren_none _ h₁)]

/-- Constants from `p` on become unknowns. -/
def Ty.abs (p : Nat) : Ty → Ty
  | .con i => if i < p then .con i else .unk (i - p)
  | .arr a b => .arr (a.abs p) (b.abs p)
  | .typ a => .typ (a.abs p)
  | .rcd r => .rcd (r.abs p)
  | .cons l a r => .cons l (a.abs p) (r.abs p)
  | .app c a => .app c (a.abs p)
  | .lam m a => .lam m (a.abs p)
  | t => t

/-- The unknowns are not type constructors. -/
theorem Ty.abs_cs {p : Nat} {M : List Kind} (hM : ∀ i m, p ≤ i → M[i]? ≠ some (.con m)) : ∀ {t : Ty} {κ : Kind} {o : Option Nat}, t.WF M κ o → (t.abs p).Cs (· < p)
  | .con i, _, _, _ => by unfold Ty.abs; split <;> first | assumption | trivial
  | .arr _ _, .ty, _, h => ⟨abs_cs hM h.1, abs_cs hM h.2⟩
  | .typ a, .ty, _, h => abs_cs (t := a) hM h
  | .rcd a, .ty, _, h => abs_cs (t := a) hM h
  | .cons _ _ _, .row _, _, h => ⟨abs_cs hM h.2.1, abs_cs hM h.2.2.1⟩
  | .app c _, .ty, _, h => ⟨Nat.lt_of_not_le fun hc => h.1.elim fun m h => hM c m hc h.1, abs_cs hM h.2⟩
  | .lam _ a, .con _, _, h => abs_cs (t := a) hM h.2
  | .int, _, _, _ | .bool, _, _, _ | .nil, _, _, _ | .bv _ _, _, _, _ => trivial

theorem Ty.abs_gen {p c : Nat} {M : List Kind} (hM : M.length = p + c) : ∀ {t : Ty} {κ : Kind} {o : Option Nat}, t.WF M κ o → (t.abs p).fillIn (gen p c) = t
  | .int, _, _, _ | .bool, _, _, _ | .nil, _, _, _ | .bv _ _, _, _, _ => rfl
  | .con i, κ, _, h => by
    have hi : i < M.length := by
      cases κ with
      | ty | con _ => exact (List.getElem?_eq_some_iff.mp h).1
      | row _ => obtain ⟨_, h, _⟩ := h; exact (List.getElem?_eq_some_iff.mp h).1
    unfold Ty.abs; split
    · rfl
    · simp only [fillIn, gen, show i - p < c by omega, ite_true]; congr 1; omega
  | .arr _ _, .ty, _, h => by simp only [Ty.abs, fillIn]; rw [abs_gen hM h.1, abs_gen hM h.2]
  | .typ a, .ty, _, h => by simp only [Ty.abs, fillIn]; rw [abs_gen (t := a) hM h]
  | .rcd a, .ty, _, h => by simp only [Ty.abs, fillIn]; rw [abs_gen (t := a) hM h]
  | .app _ _, .ty, _, h => by simp only [Ty.abs, fillIn]; rw [abs_gen hM h.2]
  | .lam _ a, .con _, _, h => by simp only [Ty.abs, fillIn]; rw [abs_gen (t := a) hM h.2]
  | .cons _ _ _, .row _, _, h => by simp only [Ty.abs, fillIn]; rw [abs_gen hM h.2.1, abs_gen hM h.2.2.1, insert_above h.2.2.1 h.2.2.2]

/-- The same for `Den` -/
theorem Den.fill_fit {p k c : Nat} {f : Nat → Ty} {M : List Kind} (hf : ∀ j, c ≤ j → f j = .nil) : ∀ {d : Den}, (d.fillIn (gen p c)).WF M → d.Cs (· < p) →
    (d.fillIn (gen p c)).subst (fit p k f) = OneML.Principal.at_ k d f
  | .sm t, h, h' => by simp only [at_, fillIn, subst]; rw [Principal.fill_fit (x := t) (κ := .ty) hf h h']
  | .tc _ t, h, h' => by simp only [at_, fillIn, subst]; rw [Principal.fill_fit (x := t) (κ := .ty) hf h h']
  | .mod _ b, h, h' => by
    have := fill_fit (k := k) hf h.2 h'.2
    simp only [at_, fillIn, subst] at this ⊢; rw [Principal.fill_fit (k := k) hf h.1 h'.1, this]
  | .fct _ _ Γ, h, h' => by have := fill_fit (k := k) (d := Γ) hf h.2 h'; simp only [at_, fillIn, subst] at this ⊢; rw [this]
  | .poly _ _ _, h, h' => by
    have h₁ := fill_fit (k := k) hf h.1 h'.1; have h₂ := fill_fit (k := k) hf h.2 h'.2
    simp only [at_, fillIn, subst] at h₁ h₂ ⊢; rw [h₁, h₂]
  | .nil, _, _ | .tail _, _, _ => rfl
  | .bind _ _, h, h' => by
    have h₁ := fill_fit (k := k) hf h.1 h'.1; have h₂ := fill_fit (k := k) hf h.2 h'.2
    simp only [at_, fillIn, subst] at h₁ h₂ ⊢; rw [h₁, h₂]
  | .field _ _ _, h, h' => by
    have h₁ := fill_fit (k := k) hf h.2.1 h'.1; have h₂ := fill_fit (k := k) hf h.2.2 h'.2
    simp only [at_, fillIn, subst] at h₁ h₂ ⊢; rw [h₁, h₂]

theorem DenS.fill_fit {p k c : Nat} {f : Nat → Ty} {M : List Kind} (hf : ∀ j, c ≤ j → f j = .nil) {D : DenS} (h : (D.map (fillIn (gen p c))).WF M) (h' : D.All fun t _ => t.Cs (· < p)) :
    (D.map (fillIn (gen p c))).map (Ty.subst (fit p k f)) = D.at_ k f := by
  -- both conditions on the types of `D`
  have both : ∀ {D : DenS}, (D.map (fillIn (gen p c))).WF M → D.All (fun t _ => t.Cs (· < p)) → D.All fun t κ => (t.fillIn (gen p c)).WF M κ ∧ t.Cs (· < p) := by
    intro D
    induction D with
    | sm t => exact fun h h' => ⟨h, h'⟩
    | nil => exact fun _ _ => trivial
    | mod r b ih => exact fun h h' => ⟨by obtain ⟨⟨ls, h₁⟩, _⟩ := h; obtain ⟨⟨_, h₂⟩, _⟩ := h'; exact ⟨ls, h₁, h₂⟩, ih h.2 h'.2⟩
    | field _ _ _ ih ih' => exact fun h h' => ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
    | fct _ V us _ _ _ =>
      refine fun h h' => ⟨fun t ht => ⟨h.1 _ (List.mem_map.mpr ⟨_, ht, rfl⟩), h'.1 t ht⟩, fun κ t ht => ⟨h.2 κ _ (List.mem_map.mpr ⟨_, ht, rfl⟩), h'.2 κ t ht⟩⟩
  rw [DenS.map_map]
  exact DenS.map_congr (fun t κ h => Principal.fill_fit hf h.1 h.2) (both h h')

/-! ## Descriptions -/

def views : Den → List (Option Ty)
  | .bind d Γ => d.view :: views Γ
  | _ => []

theorem views_subst (s : Nat → Ty) : ∀ Γ : Den, views (Γ.subst s) = (views Γ).map (Option.map (Ty.subst s))
  | .bind d Γ => by
    have : (d.subst s).view = d.view.map (Ty.subst s) := by
      cases d with
      | poly _ _ a => cases a <;> rfl
      | _ => rfl
    simp [views, Den.subst, views_subst s Γ, this]
  | .sm _ | .tc _ _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .tail _ | .field _ _ _ => rfl

theorem views_WF {K : List Kind} {t : Ty} : ∀ {Γ : Den}, Γ.WF K → some t ∈ views Γ → t.WF K .ty
  | .bind d Γ, h, h' => by
    rcases List.mem_cons.mp h' with e | h'
    · exact Den.view_WF h.1 e.symm
    · exact views_WF (Γ := Γ) h.2 h'
  | .sm _, _, h | .tc _ _, _, h | .mod _ _, _, h | .fct _ _ _, _, h | .poly _ _ _, _, h | .nil, _, h | .tail _, _, h | .field _ _ _, _, h => by simp [views] at h

/-- The signature is right for the definition under every replacement of the constants in scope. `D` is the result with definitions. -/
def Right (K : List Kind) (s : SigF) (e : ExpF) (Γ : Den) (us : List Known) (news : List Kind) (D : Den) : Prop :=
  ∀ (K₂ : List Kind) (r : Nat → Ty), Repl K K₂ r → ∀ ns b, Body s e (Γ.subst r) K₂ ns b ↔
    ns = news ∧ ∃ f, FillsS (us.map (Known.map (Ty.subst r))) K₂ s.kinds news f ∧ b = at_ K₂.length D f

/-- The scope of a result with its unknowns as constants -/
abbrev genK (ps news : List Kind) (us : List Known) : List Kind := (ps ++ news) ++ us.map Known.kind

/-- `D` describes `d`, without definitions. -/
inductive Rep : List Kind → Den → DenS → Prop
  | sm {K : List Kind} (t : Ty) : Rep K (.sm t) (.sm t)
  | nil {K : List Kind} : Rep K .nil .nil
  | mod {K : List Kind} (r : Ty) {b : Den} {B : DenS} : Rep K b B → Rep K (.mod r b) (.mod r B)
  | field {K : List Kind} (l : String) {d b : Den} {D B : DenS} : Rep K d D → Rep K b B → Rep K (.field l d b) (.field l D B)
  /-- A functor: the signature is right, and its result describes the result with definitions, for the most general choice of the unknowns. -/
  | fct {K : List Kind} {s : SigF} {e : ExpF} {Γ : Den} {us : List Known} {news : List Kind} {D₀ : Den} {res : DenS} :
      (∀ κ t, Known.is κ t ∈ us → t.WF K κ) → Right K s e Γ us news D₀ → D₀.Cs (· < (s.kinds ++ news).length) → res.All (fun t _ => t.Cs (· < (s.kinds ++ news).length)) →
      (D₀.fillIn (gen (s.kinds ++ news).length us.length)).WF (genK s.kinds news us) →
      Rep (genK s.kinds news us) (D₀.fillIn (gen (s.kinds ++ news).length us.length)) (res.map (fillIn (gen (s.kinds ++ news).length us.length))) →
      Rep K (.fct s e Γ) (.fct s (views Γ) us news res)

theorem Rep.wf {K : List Kind} {d : Den} {D : DenS} (h : Rep K d D) : d.WF K → D.WF K := by
  induction h with
  | sm t => exact fun h => h
  | nil => exact fun _ => trivial
  | mod r _ ih => exact fun h => ⟨⟨_, h.1⟩, ih h.2⟩
  | field l _ _ ih ih' => exact fun h => ⟨ih h.2.1, ih' h.2.2⟩
  | fct hu _ _ _ _ _ _ => exact fun h => ⟨fun t ht => views_WF h.2 ht, hu⟩

theorem Repl.comp {K K₂ K₃ : List Kind} {s s' : Nat → Ty} (h : Repl K K₂ s) (h' : Repl K₂ K₃ s') : Repl K K₃ fun i => (s i).subst s' := fun i k hi => Ty.subst_WF h' (h i k hi)

/-- **Descriptions are stable** under replacing constants in scope by types. -/
theorem Rep.subst {K : List Kind} {d : Den} {D : DenS} (h : Rep K d D) : ∀ {K₂ : List Kind} {r : Nat → Ty}, Repl K K₂ r → d.WF K → Rep K₂ (d.subst r) (D.map (Ty.subst r)) := by
  induction h with
  | sm t => exact fun _ _ => .sm _
  | nil => exact fun _ _ => .nil
  | mod r _ ih => exact fun hr h => .mod _ (ih hr h.2)
  | field l _ _ ih ih' => exact fun hr h => .field l (ih hr h.2.1) (ih' hr h.2.2)
  | @fct K s e Γ us news D₀ res hu hR hc hc' hw hg _ =>
    intro K₂ r hr h
    have key := Rep.fct (K := K₂) (s := s) (e := e) (Γ := Γ.subst r) (us := us.map (Known.map (Ty.subst r))) (news := news) (D₀ := D₀) (res := res) (fun κ t ht => by
        obtain ⟨u, hu', e⟩ := List.mem_map.mp ht
        cases u with
        | opn _ _ => cases e
        | is κ' t' => cases e; exact Ty.subst_WF hr (hu _ _ hu'))
      (fun K₃ r' hr' ns b => by
        rw [Den.subst_subst hr hr' h.2, hR K₃ _ (hr.comp hr') ns b, List.map_map]
        have : us.map (Known.map (Ty.subst fun i => (r i).subst r')) = us.map (Known.map (Ty.subst r') ∘ Known.map (Ty.subst r)) := List.map_congr_left fun u hu' => by
          cases u with
          | opn _ _ => rfl
          | is κ t => simp only [Function.comp, Known.map]; rw [Ty.subst_subst hr hr' (hu _ _ hu')]
        rw [this]) hc hc'
      (by
        have : (us.map (Known.map (Ty.subst r))).map Known.kind = us.map Known.kind := by rw [List.map_map]; exact List.map_congr_left fun u _ => by cases u <;> rfl
        simp only [genK, this, List.length_map]; exact hw)
      (by
        have : (us.map (Known.map (Ty.subst r))).map Known.kind = us.map Known.kind := by rw [List.map_map]; exact List.map_congr_left fun u _ => by cases u <;> rfl
        simp only [genK, this, List.length_map]; exact hg)
    rw [views_subst] at key; exact key

/-- A choice is a replacement of the unknowns. -/
theorem fit_repl {us : List Known} {K₂ ps news : List Kind} {f : Nat → Ty} (hu : ∀ κ t, Known.is κ t ∈ us → t.WF K₂ κ) (hf : FillsS us K₂ ps news f) :
    Repl (genK ps news us) (K₂ ++ ps ++ news) (fit (ps ++ news).length K₂.length f) := fun i κ hi => by
  unfold fit; split
  · next h =>
    rw [List.getElem?_append_left h] at hi
    refine con_WF ?_
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hi
  · next h =>
    rw [List.getElem?_append_right (by omega), List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨u, hu', rfl⟩ := hi
    cases u with
    | is κ t => rw [hf.1 _ κ t hu']; exact ((hu κ t (List.mem_of_getElem? hu')).weaken _).weaken _
    | opn n κ => exact (hf.2.1 _ n κ hu').1

/-- **Calls by signature.** In the scope `K₂`, where `r` replaces the constants of the definition, the types of the body are described by the results of the signature, and every
result of the signature describes a type of the body. -/
theorem Rep.call {K : List Kind} {s : SigF} {e : ExpF} {Γ : Den} {V : List (Option Ty)} {us : List Known} {news : List Kind} {res : DenS}
    (h : Rep K (.fct s e Γ) (.fct s V us news res)) {K₂ : List Kind} {r : Nat → Ty} (hr : Repl K K₂ r) :
    (∀ ns b, Body s e (Γ.subst r) K₂ ns b → ns = news ∧ ∃ f, FillsS (us.map (Known.map (Ty.subst r))) K₂ s.kinds news f ∧ Rep (K₂ ++ s.kinds ++ news) b (res.at_ K₂.length f)) ∧
    (∀ f, FillsS (us.map (Known.map (Ty.subst r))) K₂ s.kinds news f → ∃ b, Body s e (Γ.subst r) K₂ news b ∧ Rep (K₂ ++ s.kinds ++ news) b (res.at_ K₂.length f)) := by
  cases h with
  | @fct _ _ _ _ _ _ D₀ _ hu hR hc hc' hw hg =>
    have main : ∀ f, FillsS (us.map (Known.map (Ty.subst r))) K₂ s.kinds news f → Rep (K₂ ++ s.kinds ++ news) (at_ K₂.length D₀ f) (res.at_ K₂.length f) := fun f hf => by
      have hk : (us.map (Known.map (Ty.subst r))).map Known.kind = us.map Known.kind := by rw [List.map_map]; exact List.map_congr_left fun u _ => by cases u <;> rfl
      have hfit := fit_repl (fun κ t ht => by
        obtain ⟨u, hu', e⟩ := List.mem_map.mp ht
        cases u with
        | opn _ _ => cases e
        | is κ' t' => cases e; exact Ty.subst_WF hr (hu _ _ hu')) hf
      simp only [genK, hk] at hfit
      have hn : ∀ j, us.length ≤ j → f j = .nil := fun j hj => hf.2.2 j (by simpa using hj)
      have := hg.subst hfit hw
      rwa [Den.fill_fit hn hw hc, DenS.fill_fit hn (hg.wf hw) hc'] at this
    refine ⟨fun ns b hb => ?_, fun f hf => ⟨_, (hR K₂ r hr news _).mpr ⟨rfl, f, hf, rfl⟩, main f hf⟩⟩
    obtain ⟨rfl, f, hf, rfl⟩ := (hR K₂ r hr ns b).mp hb
    exact ⟨rfl, f, hf, main f hf⟩

theorem has_iff' {e : ExpF} {K : List Kind} {Γ : Den} {ns : List Kind} {d : Den} : Typing.has e K Γ ns d ↔ (Step Typing).has e K Γ ns d :=
  ⟨typing_elim.1 _ _ _ _ _, typing_intro.1 _ _ _ _ _⟩

/-! ## Everything has a description -/

/-- Every functor inside can be called, and what the calls give is so again. -/
inductive Live : List Kind → Den → Prop
  | sm {K : List Kind} (t : Ty) : Live K (.sm t)
  | nil {K : List Kind} : Live K .nil
  | mod {K : List Kind} (r : Ty) {b : Den} : Live K b → Live K (.mod r b)
  | field {K : List Kind} (l : String) {d b : Den} : Live K d → Live K b → Live K (.field l d b)
  | fct {K : List Kind} {s : SigF} {e : ExpF} {Γ : Den} : NoCon K → (NoCon s.kinds ∧ s.isLarge = false) → (∃ ns b, Body s e Γ K ns b) →
      (∀ K₂ r, NoCon K₂ → Repl K K₂ r → ∀ ns b, Body s e (Γ.subst r) K₂ ns b → NoCon ns) →
      (∀ K₂ r, NoCon K₂ → Repl K K₂ r → ∀ ns b, Body s e (Γ.subst r) K₂ ns b → Live (K₂ ++ s.kinds ++ ns) b) → Live K (.fct s e Γ)

theorem none_NoCon : NoCon [] := fun _ h => by simp at h

theorem NoCon.append {K K' : List Kind} (h : NoCon K) (h' : NoCon K') : NoCon (K ++ K') := fun k hk => (List.mem_append.mp hk).elim (h k) (h' k)

theorem NoCon.left {K K' : List Kind} (h : NoCon (K ++ K')) : NoCon K := fun k hk => h k (List.mem_append_left _ hk)

theorem Body.wf {s : SigF} {e : ExpF} {Γ : Den} {K ns : List Kind} {b : Den} (h : Body s e Γ K ns b) (hΓ : Γ.WF K) : b.WF (K ++ s.kinds ++ ns) := by
  obtain ⟨p, h₁, h₂⟩ := h
  exact typing_WF h₂ ⟨h₁.choose_spec.2.2, hΓ.weaken _⟩

theorem Body.subst {s : SigF} {e : ExpF} {Γ : Den} {K K₂ ns : List Kind} {b : Den} {r : Nat → Ty} (hs : s.WF) (h : Body s e Γ K ns b) (hr : Repl K K₂ r) (hΓ : Γ.WF K) :
    ∃ b', Body s e (Γ.subst r) K₂ ns b' := by
  obtain ⟨p, h₁, h₂⟩ := h
  have h₃ := typing_subst h₂ (hr.up s.kinds) ⟨h₁.choose_spec.2.2, hΓ.weaken _⟩
  rw [Den.subst, Den.subst_congr up_old hΓ] at h₃
  exact ⟨_, _, SelfF_subst hr hΓ hs (β := .tail false) trivial h₁, h₃⟩

/-- A field that is there already makes a filled-in row ill-formed. -/
theorem look_of_fill {f : Nat → Ty} {M : List Kind} {l : String} {a : Ty} : ∀ {r : Ty} {ls : List String} {o : Option Nat}, ((r.insert l a).fillIn f).WF M (.row ls) o → r.look l = none
  | .cons m c r, ls, o, h => by
    by_cases h₁ : l < m
    · simp only [Ty.insert, h₁, ite_true] at h
      have hw := WF_of_insert (show (((Ty.cons m c r).fillIn f).insert l (a.fillIn f)).WF M (.row ls) o from h)
      have h₀ := look_of_WF hw.2.2 List.mem_cons_self
      cases e : (Ty.cons m c r).look l with
      | none => rfl
      | some _ => have := look_fill_isSome (f := f) (by rw [e]; rfl : ((Ty.cons m c r).look l).isSome); rw [h₀] at this; cases this
    · simp only [Ty.insert, h₁, ite_false] at h
      have hw := WF_of_insert (show (((r.insert l a).fillIn f).insert m (c.fillIn f)).WF M (.row ls) o from h)
      by_cases e : l = m
      · subst e
        have h₀ := look_of_WF hw.2.2 List.mem_cons_self
        have := look_fill_isSome (f := f) (look_insert_isSome l a r)
        rw [h₀] at this; cases this
      · simp only [look, e, ite_false]; exact look_of_fill hw.2.2
  | .int, _, _, _ | .bool, _, _, _ | .con _, _, _, _ | .unk _, _, _, _ | .arr _ _, _, _, _ | .typ _, _, _, _ | .rcd _, _, _, _ | .nil, _, _, _ | .app _ _, _, _, _ | .lam _ _, _, _, _ | .bv _ _, _, _, _ => rfl

/-- The unknowns of a result as constants before the others, and after them -/
theorem gen_move {p c : Nat} {M : List Kind} : ∀ {x : Ty} {κ : Kind} {o : Option Nat}, ((x.subst (lift 0 c)).fillIn (gen 0 c)).WF M κ o → x.Cs (· < p) →
    ((x.subst (lift 0 c)).fillIn (gen 0 c)).subst (ren (toDef 0 c p)) = x.fillIn (gen p c)
  | .int, _, _, _, _ | .bool, _, _, _, _ | .nil, _, _, _, _ | .bv _ _, _, _, _, _ => rfl
  | .con i, _, _, _, h => by
    simp only [Ty.subst, lift, Nat.not_lt_zero, ite_false, fillIn, ren, toDef, Nat.zero_add, show ¬ i + c < c by omega, Nat.add_sub_cancel]
  | .unk j, _, _, _, _ => by
    simp only [Ty.subst, fillIn, gen]; split
    · next h => simp only [Ty.subst, ren, toDef, Nat.not_lt_zero, ite_false, Nat.zero_add, h, ite_true]; congr 1; omega
    · rfl
  | .arr _ _, .ty, _, h, h' => by simp only [Ty.subst, fillIn] at h ⊢; rw [gen_move h.1 h'.1, gen_move h.2 h'.2]
  | .typ a, .ty, _, h, h' => by simp only [Ty.subst, fillIn] at h ⊢; rw [gen_move (x := a) (κ := .ty) h h']
  | .rcd a, .ty, _, h, h' => by simp only [Ty.subst, fillIn] at h ⊢; rw [gen_move (x := a) (κ := .row []) h h']
  | .app i a, .ty, _, h, h' => by
    simp only [Ty.subst, lift, Nat.not_lt_zero, ite_false, appTy, fillIn, ren, toDef, Nat.zero_add, show ¬ i + c < c by omega, Nat.add_sub_cancel] at h ⊢; rw [← gen_move (x := a) (κ := .ty) h.2 h'.2]
  | .lam _ a, .con _, _, h, h' => by simp only [Ty.subst, fillIn] at h ⊢; rw [gen_move (x := a) (κ := .ty) h.2 h']
  | .cons l a r, κ, o, h, h' => by
    simp only [Ty.subst] at h ⊢
    cases κ with
    | ty | con _ =>
      exfalso
      have := look_fill_isSome (f := gen 0 c) (look_insert_isSome l (a.subst (lift 0 c)) (r.subst (lift 0 c)))
      generalize ((r.subst (lift 0 c)).insert l (a.subst (lift 0 c))).fillIn (gen 0 c) = z at h this
      cases z <;> first | (simp [look] at this; done) | exact h
    | row ls =>
      have h₀ := look_of_fill h
      rw [fillIn_insert h₀] at h ⊢
      have hw := WF_of_insert h
      rw [insert_subst _ (look_of_WF hw.2.2 List.mem_cons_self), gen_move hw.2.1 h'.1, gen_move hw.2.2 h'.2]; rfl

theorem Den.gen_move {p c : Nat} {M : List Kind} : ∀ {d : Den}, (OneML.Principal.at_ c d (gen 0 c)).WF M → d.Cs (· < p) → (OneML.Principal.at_ c d (gen 0 c)).subst (ren (toDef 0 c p)) = d.fillIn (gen p c)
  | .sm t, h, h' => by simp only [at_, Den.subst, Den.fillIn] at h ⊢; rw [Principal.gen_move (x := t) (κ := .ty) h h']
  | .tc _ t, h, h' => by simp only [at_, Den.subst, Den.fillIn] at h ⊢; rw [Principal.gen_move (x := t) (κ := .ty) h h']
  | .mod _ b, h, h' => by
    have := gen_move (d := b) h.2 h'.2
    simp only [at_, Den.subst, Den.fillIn] at h this ⊢; rw [Principal.gen_move h.1 h'.1, this]
  | .fct _ _ Γ, h, h' => by have := gen_move (d := Γ) h.2 h'; simp only [at_, Den.subst, Den.fillIn] at this ⊢; rw [this]
  | .poly _ Γ a, h, h' => by
    have h₁ := gen_move (d := Γ) h.1 h'.1; have h₂ := gen_move (d := a) h.2 h'.2
    simp only [at_, Den.subst, Den.fillIn] at h₁ h₂ ⊢; rw [h₁, h₂]
  | .nil, _, _ | .tail _, _, _ => rfl
  | .bind d Γ, h, h' => by
    have h₁ := gen_move (d := d) h.1 h'.1; have h₂ := gen_move (d := Γ) h.2 h'.2
    simp only [at_, Den.subst, Den.fillIn] at h₁ h₂ ⊢; rw [h₁, h₂]
  | .field _ d b, h, h' => by
    have h₁ := gen_move (d := d) h.2.1 h'.1; have h₂ := gen_move (d := b) h.2.2 h'.2
    simp only [at_, Den.subst, Den.fillIn] at h₁ h₂ ⊢; rw [h₁, h₂]

/-- The use of an unknown, with the constants of the scope -/
def Use.toKnown (K : List Kind) : Use → Known
  | .known i => .is ((K[i]?).getD .ty) (.con i)
  | .opn n κ => .opn n κ

theorem fills_iff {K K₂ ps ns : List Kind} {us : List Use} {r f : Nat → Ty} : Fills us r K₂ ps ns f ↔ FillsS ((us.map (Use.toKnown K)).map (Known.map (Ty.subst r))) K₂ ps ns f := by
  have get : ∀ j : Nat, ((us.map (Use.toKnown K)).map (Known.map (Ty.subst r)))[j]? = (us[j]?).map fun u => Known.map (Ty.subst r) (Use.toKnown K u) := fun j => by
    simp only [List.getElem?_map, Option.map_map]; rfl
  unfold Fills FillsS
  refine and_congr ⟨fun h j κ t hj => ?_, fun h j i hj => ?_⟩ (and_congr ⟨fun h j n κ hj => ?_, fun h j n κ hj => ?_⟩ (by simp))
  · rw [get] at hj
    cases hu : us[j]? with
    | none => rw [hu] at hj; cases hj
    | some u =>
      rw [hu] at hj
      cases u with
      | known i => cases hj; exact h j i hu
      | opn _ _ => cases hj
  · exact h j _ _ (by rw [get, hj]; rfl)
  · rw [get] at hj
    cases hu : us[j]? with
    | none => rw [hu] at hj; cases hj
    | some u =>
      rw [hu] at hj
      cases u with
      | known i => cases hj
      | opn _ _ => cases hj; exact h j _ _ hu
  · exact h j _ _ (by rw [get, hj]; rfl)

open Classical in
/-- `stable_signature` in the form of `Right`, together with a body type for the most general choice of the unknowns -/
theorem right_signature {K : List Kind} {s : SigF} {e : ExpF} {Γ : Den} (hK : NoCon K) (hs : s.WF) (hΓ : Γ.WF K) (h₀ : ∃ ns b, Body s e Γ K ns b) :
    ∃ us news D, (∀ u ∈ us, u.kind.NC) ∧ (∀ κ t, Known.is κ t ∈ us → t.WF K κ) ∧ Right K s e Γ us news D ∧ D.Cs (· < (s.kinds ++ news).length) ∧
      ∃ r₀, Repl K (us.map Known.kind) r₀ ∧ Body s e (Γ.subst r₀) (us.map Known.kind) news (at_ us.length D (gen 0 us.length)) := by
  obtain ⟨σ, hinj, hlt, hopn, hcs, hσ⟩ := stable_signature hK hs hΓ h₀
  let us := σ.us.map (Use.toKnown K)
  let cs := us.map Known.kind
  let c := us.length
  have hc : cs.length = c := by simp [cs, c]
  have hcu : c = σ.us.length := by simp [c, us]
  have hR : Right K s e Γ us σ.news σ.res := fun K₂ r hr ns b => by
    rw [hσ K₂ r hr ns b]
    constructor
    · rintro ⟨rfl, f, hf, rfl⟩; exact ⟨rfl, f, fills_iff.mp hf, rfl⟩
    · rintro ⟨rfl, f, hf, rfl⟩; exact ⟨rfl, f, fills_iff.mpr hf, rfl⟩
  have hget : ∀ (j : Nat) u, σ.us[j]? = some u → cs[j]? = some (Use.toKnown K u).kind := fun j u hj => by simp only [cs, us, List.getElem?_map, hj, Option.map_some]
  -- the most general choice
  let r₀ : Nat → Ty := fun i => if h : ∃ j : Nat, σ.us[j]? = some (Use.known i) then .con h.choose else match K[i]? with | some .ty => .int | _ => .nil
  have hr₀ : Repl K cs r₀ := fun i k hi => by
    simp only [r₀]; split
    · next h => refine con_WF ?_; rw [hget _ _ h.choose_spec]; simp [Use.toKnown, Known.kind, hi]
    · rw [hi]; cases k <;> first | trivial | exact (hK.at hi).elim
  have hf₀ : Fills σ.us r₀ cs s.kinds σ.news (gen 0 c) := by
    refine ⟨fun j i hj => ?_, fun j n κ hj => ?_, fun j hj => by simp [gen, hcu]; omega⟩
    · have hjl := (List.getElem?_eq_some_iff.mp hj).1
      have h : ∃ j : Nat, σ.us[j]? = some (Use.known i) := ⟨j, hj⟩
      simp only [r₀, h, dite_true, gen, show j < c by omega, ite_true]
      rw [hinj _ _ _ hj h.choose_spec, Nat.zero_add]
    · have hjl := (List.getElem?_eq_some_iff.mp hj).1
      simp only [gen, show j < c by omega, ite_true, Nat.zero_add]
      refine ⟨((con_WF (hget _ _ hj)).weaken _).weaken _, ?_⟩
      show j < _; omega
  have hbody : Body s e (Γ.subst r₀) cs σ.news (at_ c σ.res (gen 0 c)) := (hσ cs r₀ hr₀ _ _).mpr ⟨rfl, _, hf₀, by rw [hc]⟩
  refine ⟨us, σ.news, σ.res, fun u hu => ?_, fun κ t ht => ?_, hR, hcs, r₀, hr₀, hbody⟩
  · obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hu
    cases u with
    | opn n κ => exact hopn n κ hu'
    | known i =>
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hu'
      simp only [Use.toKnown, Known.kind, List.getElem?_eq_getElem (hlt j i hj), Option.getD_some]
      exact hK _ (List.getElem_mem _)
  obtain ⟨u, hu, e⟩ := List.mem_map.mp ht
  cases u with
  | opn _ _ => cases e
  | known i =>
    cases e
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hu
    rw [List.getElem?_eq_getElem (hlt j i hj)]
    exact con_WF (List.getElem?_eq_getElem (hlt j i hj))

/-- The unknowns move behind the other constants. -/
theorem gen_repl (ps news : List Kind) (us : List Known) :
    Repl (us.map Known.kind ++ ps ++ news) (genK ps news us) (ren (toDef 0 us.length (ps ++ news).length)) := by
  have := toDef_repl (K := []) (ms := us.map Known.kind) (ps := ps) (n := news)
  simpa [genK] using this

theorem gen_WF {K : List Kind} {s : SigF} {e : ExpF} {Γ : Den} {us : List Known} {news : List Kind} {D : Den} (hΓ : Γ.WF K) (hc : D.Cs (· < (s.kinds ++ news).length))
    (h : ∃ r₀, Repl K (us.map Known.kind) r₀ ∧ Body s e (Γ.subst r₀) (us.map Known.kind) news (at_ us.length D (gen 0 us.length))) :
    (D.fillIn (gen (s.kinds ++ news).length us.length)).WF (genK s.kinds news us) := by
  obtain ⟨r₀, hr₀, hb⟩ := h
  have hwb := hb.wf (Den.subst_WF hr₀ hΓ)
  have := Den.subst_WF (gen_repl s.kinds news us) hwb
  rwa [Den.gen_move hwb hc] at this

/-- **Signatures without definitions.** If all functors inside can be called, there is a description without definitions, also for functors that return functors. -/
theorem free_signature {K : List Kind} {d : Den} (h : Live K d) : d.WF K → ∃ D, Rep K d D := by
  induction h with
  | sm t => exact fun _ => ⟨_, .sm t⟩
  | nil => exact fun _ => ⟨_, .nil⟩
  | mod r _ ih => exact fun h => (ih h.2).imp' (DenS.mod r) fun _ h => .mod r h
  | field l _ _ ih ih' => intro h; obtain ⟨_, h₁⟩ := ih h.2.1; obtain ⟨_, h₂⟩ := ih' h.2.2; exact ⟨_, .field l h₁ h₂⟩
  | @fct K s e Γ hK hsK h₀ h₁ _ ih =>
    intro hw
    obtain ⟨us, news, D₀, huK, hu, hR, hcs, hgen⟩ := right_signature hK hw.1 hw.2 h₀
    have hwg := gen_WF hw.2 hcs hgen
    obtain ⟨r₀, hr₀, hbody⟩ := hgen
    have hwb := hbody.wf (Den.subst_WF hr₀ hw.2)
    have hcK : NoCon (us.map Known.kind) := fun k hk => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hk; exact huK u hu
    have hnK := h₁ _ r₀ hcK hr₀ _ _ hbody
    obtain ⟨D, hD⟩ := ih _ r₀ hcK hr₀ _ _ hbody hwb
    have hno : ∀ i m, (s.kinds ++ news).length ≤ i → (genK s.kinds news us)[i]? ≠ some (.con m) := fun i m _ h => ((hsK.1.append hnK).append hcK).at h
    have hD' := hD.subst (gen_repl s.kinds news us) hwb
    rw [Den.gen_move hwb hcs] at hD'
    have hlen : (genK s.kinds news us).length = (s.kinds ++ news).length + us.length := by simp [genK]; omega
    have hwD := hD'.wf hwg
    let res := (D.map (Ty.subst (ren (toDef 0 us.length (s.kinds ++ news).length)))).map (Ty.abs (s.kinds ++ news).length)
    have hres : res.map (fillIn (gen (s.kinds ++ news).length us.length)) = D.map (Ty.subst (ren (toDef 0 us.length (s.kinds ++ news).length))) := by
      simp only [res]; rw [DenS.map_map (Ty.abs _)]; exact DenS.map_id (fun t κ h => Ty.abs_gen hlen h) hwD
    exact ⟨_, .fct (us := us) (res := res) hu hR hcs (DenS.all_map (P := fun t κ => t.WF _ κ) (fun t κ h => Ty.abs_cs hno h) hwD) hwg (by rw [hres]; exact hD')⟩

/-! ## Programs whose signatures have no functor fields -/

def SigF.FO : SigF → Prop
  | .base _ => True
  | .large _ _ _ => False
  | .func _ _ _ _ => False
  | .con _ _ _ => False
  | .val _ _ _ _ => False

/-- No signature in the program has a functor field, a type constructor, a polymorphic value or a large rest, and no field is polymorphic. Functors may return functors, and may be fields of modules. -/
def ExpF.FO : ExpF → Prop
  | .lam e => e.FO
  | .app f e => f.FO ∧ e.FO
  | .ext e _ e' => e.FO ∧ e'.FO
  | .drop e _ | .dot e _ => e.FO
  | .seal e s => e.FO ∧ s.FO
  | .let_ e e' => e.FO ∧ e'.FO
  | .fn s e => s.FO ∧ e.FO
  | .any s => s.FO
  | .ref e => e.FO
  | .tcon _ _ | .extP _ _ _ | .low _ | .anyV _ _ => False
  | _ => True

theorem self_FO {s : SigF} {K : List Kind} {Γ p : Den} (hs : s.FO) (h : SelfF s K Γ p) : ∃ t, p = .sm t := by
  cases s with
  | base g =>
    obtain ⟨r, _, h, _⟩ := h
    rcases h with ⟨h, _⟩ | ⟨_, h⟩
    · exact ⟨_, h⟩
    · exact absurd rfl h
  | func _ _ _ _ => exact hs.elim
  | con _ _ => exact hs.elim
  | val _ _ _ _ => exact hs.elim
  | large _ _ _ => exact hs.elim

theorem small_FO {s : SigF} (hs : s.FO) : s.isLarge = false := by cases s <;> first | rfl | exact hs.elim

theorem self_NoCon {s : SigF} (hs : s.FO) : NoCon s.kinds := fun k hk => by
  cases s with
  | base g =>
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hk
    cases k with
    | ty | row _ => trivial
    | con _ =>
    rcases kinds_cases hj with h | ⟨_, m, hm, _⟩
    · exact sig_not_con h
    · simp [SigF.conKinds] at hm
  | func _ _ _ _ => exact hs.elim
  | con _ _ => exact hs.elim
  | val _ _ _ _ => exact hs.elim
  | large _ _ _ => exact hs.elim

theorem Live.subst {K : List Kind} {d : Den} (h : Live K d) : ∀ {K₂ : List Kind} {r : Nat → Ty}, NoCon K₂ → Repl K K₂ r → d.WF K → Live K₂ (d.subst r) := by
  induction h with
  | sm t => exact fun _ _ _ => .sm _
  | nil => exact fun _ _ _ => .nil
  | mod r _ ih => exact fun hK hr h => .mod _ (ih hK hr h.2)
  | field l _ _ ih ih' => exact fun hK hr h => .field l (ih hK hr h.2.1) (ih' hK hr h.2.2)
  | @fct K s e Γ _ hs h₀ hn h₁ _ =>
    intro K₂ r hK hr h
    obtain ⟨ns, b, hb⟩ := h₀
    refine .fct hK hs ?_ (fun K₃ r' hK' hr' ns b hb => hn K₃ _ hK' (hr.comp hr') ns b (by rwa [Den.subst_subst hr hr' h.2] at hb))
      fun K₃ r' hK' hr' ns b hb => h₁ K₃ _ hK' (hr.comp hr') ns b (by rwa [Den.subst_subst hr hr' h.2] at hb)
    obtain ⟨b', hb'⟩ := hb.subst h.1 hr h.2
    exact ⟨ns, b', hb'⟩

theorem con_repl (K ms : List Kind) : Repl K (K ++ ms) fun i => .con i := fun i _ hi => con_WF (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi)

theorem Live.weaken {K : List Kind} {d : Den} (ms : List Kind) (hK : NoCon (K ++ ms)) (h : Live K d) (hw : d.WF K) : Live (K ++ ms) d := by
  have := h.subst hK (con_repl K ms) hw
  rwa [Den.subst_id (fun _ _ => rfl) hw] at this

/-- Forget constants that do not occur. -/
def forget (K ms : List Kind) (i : Nat) : Ty := if i < K.length then .con i else match (K ++ ms)[i]? with | some .ty => .int | _ => .nil

theorem Live.down {K ms : List Kind} {d : Den} (hK : NoCon (K ++ ms)) (h : Live (K ++ ms) d) (hw : d.WF K) : Live K d := by
  have hr : Repl (K ++ ms) K (forget K ms) := fun i k hi => by
    unfold forget; split
    · next h => rw [List.getElem?_append_left h] at hi; exact con_WF hi
    · rw [hi]; cases k <;> first | trivial | exact (hK.at hi).elim
  have := h.subst hK.left hr (hw.weaken ms)
  rwa [Den.subst_id (K := K) (fun i hi => by simp [forget, hi]) hw] at this

theorem Live.big {K : List Kind} {m b : Den} {r : Ty} (h : Live K m) (hm : m.IsMod r b) : Live K b := by
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
  · exact .nil
  · cases h; assumption

theorem Live.mk {K : List Kind} {m b : Den} {r : Ty} (h : Live K b) (hm : m.IsMod r b) : Live K m := by
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
  · exact .sm _
  · exact .mod _ h

theorem Live.look {K : List Kind} {l : String} {F : Den} : ∀ {b : Den}, Live K b → b.look l = some F → Live K F
  | .field l' d b, h, h' => by
    cases h with
    | field _ hd hb =>
      by_cases e : l = l'
      · simp only [Den.look, e, ite_true, Option.some.injEq] at h'; exact h' ▸ hd
      · simp only [Den.look, e, ite_false] at h'; exact Live.look hb h'
  | .sm _, _, h | .tc _ _, _, h | .mod _ _, _, h | .fct _ _ _, _, h | .poly _ _ _, _, h | .nil, _, h | .tail _, _, h | .bind _ _, _, h => by cases h

theorem Live.without {K : List Kind} {l : String} : ∀ {b : Den}, Live K b → Live K (b.without l)
  | .field l' d b, h => by
    cases h with
    | field _ hd hb =>
      by_cases e : l = l'
      · simp only [Den.without, e, ite_true]; exact hb
      · simp only [Den.without, e, ite_false]; exact .field _ hd (Live.without hb)
  | .sm _, h | .tc _ _, h | .mod _ _, h | .fct _ _ _, h | .poly _ _ _, h | .nil, h | .tail _, h | .bind _ _, h => h

/-- The value of a name: what it stands for is live, or it stands for a value whose types are. -/
def LiveV (K : List Kind) (d : Den) : Prop :=
  Live K d ∨ ∃ e Γ a, d = .poly e Γ a ∧ ∀ K₂ r, NoCon K₂ → Repl K K₂ r → ∀ ns d, Typing.has e K₂ (Γ.subst r) ns d → NoCon ns ∧ Live (K₂ ++ ns) d

def LiveE (K : List Kind) : Den → Prop
  | .bind d Γ => LiveV K d ∧ LiveE K Γ
  | .nil | .tail _ => True
  | _ => False

theorem LiveE.subst {K K₂ : List Kind} {r : Nat → Ty} (hK : NoCon K₂) (hr : Repl K K₂ r) : ∀ {Γ : Den}, LiveE K Γ → Γ.WF K → LiveE K₂ (Γ.subst r)
  | .bind d Γ, h, hw => by
    refine ⟨?_, LiveE.subst (Γ := Γ) hK hr h.2 hw.2⟩
    rcases h.1 with hl | ⟨e, Γ₀, a, rfl, hl⟩
    · exact .inl (hl.subst hK hr hw.1)
    · exact .inr ⟨e, _, _, rfl, fun K₃ r' hK' hr' ns d hd => by
        rw [Den.subst_subst hr hr' hw.1.1] at hd; exact hl K₃ _ hK' (hr.comp hr') ns d hd⟩
  | .nil, _, _ | .tail _, _, _ => trivial
  | .sm _, h, _ | .mod _ _, h, _ | .fct _ _ _, h, _ | .poly _ _ _, h, _ | .field _ _ _, h, _ => h.elim

theorem LiveE.weaken {K : List Kind} {Γ : Den} (ms : List Kind) (hK : NoCon (K ++ ms)) (h : LiveE K Γ) (hw : Γ.WF K) : LiveE (K ++ ms) Γ := by
  have := h.subst hK (con_repl K ms) hw
  rwa [Den.subst_id (fun _ _ => rfl) hw] at this

theorem LiveE.get {K : List Kind} {E : Den} : ∀ {Γ : Den} {x : Nat}, LiveE K Γ → Γ.get x = some E → LiveV K E
  | .bind _ _, 0, h, h' => by cases h'; exact h.1
  | .bind _ Γ, x + 1, h, h' => LiveE.get (Γ := Γ) (x := x) h.2 h'
  | .sm _, _, _, h | .mod _ _, _, _, h | .fct _ _ _, _, _, h | .poly _ _ _, _, _, h | .nil, _, _, h | .tail _, _, _, h | .field _ _ _, _, _, h => by cases h

theorem live_typing : ∀ (e : ExpF), e.FO → ∀ (K : List Kind) (Γ : Den), NoCon K → LiveE K Γ → Γ.WF K → ∀ ns d, Typing.has e K Γ ns d → NoCon ns ∧ Live (K ++ ns) d
  | .var x, _, K, Γ, hK, hΓ, hw, ns, d, h => by
    obtain ⟨rfl, E, h, h'⟩ := has_iff'.mp h
    refine ⟨none_NoCon, ?_⟩
    rw [List.append_nil]
    rcases h' with ⟨e, Γ₀, a, rfl, h'⟩ | ⟨hn, rfl⟩
    · rcases hΓ.get h with hv | ⟨_, _, _, e', hv⟩
      · cases hv
      · cases e'
        have hw₀ := (Den.get_WF hw h).1
        have := (hv K _ hK (fun i k hi => con_WF hi) [] d (by rw [Den.subst_id (fun _ _ => rfl) hw₀]; exact h')).2
        rwa [List.append_nil] at this
    · rcases hΓ.get h with hv | ⟨_, _, _, e', _⟩
      · exact hv
      · exact absurd e' (hn _ _ _)
  | .int, _, _, _, _, _, _, _, _, h => by obtain ⟨rfl, rfl⟩ := has_iff'.mp h; exact ⟨none_NoCon, .sm _⟩
  | .bool, _, _, _, _, _, _, _, _, h => by obtain ⟨rfl, rfl⟩ := has_iff'.mp h; exact ⟨none_NoCon, .sm _⟩
  | .emp, _, _, _, _, _, _, _, _, h => by obtain ⟨rfl, rfl⟩ := has_iff'.mp h; exact ⟨none_NoCon, .sm _⟩
  | .lam _, _, _, _, _, _, _, _, _, h => by obtain ⟨rfl, _, _, _, rfl, _⟩ := has_iff'.mp h; exact ⟨none_NoCon, .sm _⟩
  | .ref _, _, _, _, _, _, _, _, _, h => by obtain ⟨rfl, _, _, rfl, _⟩ := has_iff'.mp h; exact ⟨none_NoCon, .sm _⟩
  | .typ _, _, _, _, _, _, _, _, _, h => by obtain ⟨rfl, _, rfl, _⟩ := has_iff'.mp h; exact ⟨none_NoCon, .sm _⟩
  | .seal _ s, hf, _, _, _, _, _, _, _, h => by
    obtain ⟨rfl, _, _, _, _, _, _, _, _, h⟩ := has_iff'.mp h
    obtain ⟨_, rfl⟩ := self_FO hf.2 h; exact ⟨self_NoCon hf.2, .sm _⟩
  | .any s, hf, _, _, _, _, _, _, _, h => by
    obtain ⟨rfl, _, h⟩ := has_iff'.mp h
    obtain ⟨_, rfl⟩ := self_FO hf h; exact ⟨self_NoCon hf, .sm _⟩
  | .app f e, hf, K, Γ, hK, hΓ, hw, ns, d, h => by
    rcases has_iff'.mp h with ⟨rfl, _, _, _, _, rfl, _⟩ | ⟨F, a, ms, ms', h₁, hF, h₂, ha, hc⟩
    · exact ⟨none_NoCon, .sm _⟩
    · obtain ⟨hms, hl⟩ := live_typing f hf.1 K Γ hK hΓ hw ms F h₁
      have hl := hl.down (hK.append hms) hF
      obtain ⟨s, e₀, Γ₀, rfl, _⟩ := id hc
      cases hl with
      | fct _ hs _ hn hl =>
        obtain ⟨own, p, b, hm, hp, hb, rfl⟩ := (call_small hs.2).mp hc
        have hb' : Body s e₀ (Γ₀.subst fun i => .con i) K ns b := by rw [Den.subst_id (fun _ _ => rfl) hF.2]; exact ⟨p, hp, hb⟩
        have hns := hn K _ hK (fun i k hi => con_WF hi) ns b hb'
        have this := hl K _ hK (fun i k hi => con_WF hi) ns b hb'
        exact ⟨hns, this.subst (hK.append hns) (fill_WF (mat_fit hm ha)) (Body.wf ⟨p, hp, hb⟩ hF.2)⟩
  | .ext e l e', hf, K, Γ, hK, hΓ, hw, ns, d, h => by
    obtain ⟨rfl, m, r, big, a, ms, ms', h₁, hm, hmw, _, _, h₂, ha, hd⟩ := has_iff'.mp h
    refine ⟨none_NoCon, ?_⟩
    rw [List.append_nil]
    have ih := live_typing e hf.1 K Γ hK hΓ hw ms m h₁
    have hb := (ih.2.down (hK.append ih.1) hmw).big hm
    rcases hd with ⟨t, _, hd⟩ | ⟨_, hd⟩
    · exact hb.mk hd
    · have ih' := live_typing e' hf.2 K Γ hK hΓ hw ms' a h₂
      exact Live.mk (.field l (ih'.2.down (hK.append ih'.1) ha) hb) hd
  | .drop e l, hf, K, Γ, hK, hΓ, hw, ns, d, h => by
    obtain ⟨rfl, m, r, big, ms, h₁, hm, hmw, hd⟩ := has_iff'.mp h
    refine ⟨none_NoCon, ?_⟩
    rw [List.append_nil]
    have ih := live_typing e hf K Γ hK hΓ hw ms m h₁
    have hb := (ih.2.down (hK.append ih.1) hmw).big hm
    rcases hd with ⟨_, _, _, _, _, hd⟩ | ⟨_, hd⟩
    · exact hb.mk hd
    · exact hb.without.mk hd
  | .dot e l, hf, K, Γ, hK, hΓ, hw, ns, d, h => by
    obtain ⟨rfl, m, r, big, ms, h₁, hm, hmw, hd⟩ := has_iff'.mp h
    refine ⟨none_NoCon, ?_⟩
    rw [List.append_nil]
    have ih := live_typing e hf K Γ hK hΓ hw ms m h₁
    have hb := (ih.2.down (hK.append ih.1) hmw).big hm
    rcases hd with ⟨_, _, rfl⟩ | ⟨E, hd, h⟩
    · exact .sm _
    · have := hb.look hd
      rcases h with ⟨_, _, _, rfl, _⟩ | ⟨_, rfl⟩
      · cases this
      · exact this
  | .fn s e, hf, K, Γ, hK, hΓ, hw, ns, d, h => by
    obtain ⟨rfl, rfl, _, p, ms, b, hp, hb⟩ := has_iff'.mp h
    refine ⟨none_NoCon, ?_⟩
    rw [List.append_nil]
    suffices H : ∀ K₂ r, NoCon K₂ → Repl K K₂ r → ∀ ns b, Body s e (Γ.subst r) K₂ ns b → NoCon ns ∧ Live (K₂ ++ s.kinds ++ ns) b from
      .fct hK ⟨self_NoCon hf.1, small_FO hf.1⟩ ⟨ms, b, p, hp, hb⟩ (fun K₂ r hK₂ hr ns b h => (H K₂ r hK₂ hr ns b h).1) fun K₂ r hK₂ hr ns b h => (H K₂ r hK₂ hr ns b h).2
    rintro K₂ r hK₂ hr ns b ⟨p, hp, hb⟩
    have hΓ₂ := hΓ.subst hK₂ hr hw
    have hw₂ := Den.subst_WF hr hw
    have hKs := hK₂.append (self_NoCon hf.1)
    obtain ⟨t, rfl⟩ := self_FO hf.1 hp
    exact live_typing e hf.2 (K₂ ++ s.kinds) (.bind (.sm t) (Γ.subst r)) hKs ⟨.inl (.sm t), hΓ₂.weaken _ hKs hw₂⟩ ⟨hp.choose_spec.2.2, hw₂.weaken _⟩ ns b hb
  | .let_ e e', hf, K, Γ, hK, hΓ, hw, ns, d, h => by
    have h := has_iff'.mp h
    by_cases hv : e.isValue
    · simp only [Step, hv, ite_true] at h
      obtain ⟨a, h₁, h₂⟩ := h
      have ha := typing_WF h₁ hw; rw [List.append_nil] at ha
      exact live_typing e' hf.2 K (.bind (.poly e Γ a) Γ) hK
        ⟨.inr ⟨e, Γ, a, rfl, fun K₂ r hK₂ hr ns d hd => live_typing e hf.1 K₂ _ hK₂ (hΓ.subst hK₂ hr hw) (Den.subst_WF hr hw) ns d hd⟩, hΓ⟩ ⟨⟨hw, ha⟩, hw⟩ ns d h₂
    · simp only [Step, hv] at h
      obtain ⟨ms, a, ns', rfl, h₁, h₂⟩ := h
      obtain ⟨hms, h₃⟩ := live_typing e hf.1 K Γ hK hΓ hw ms a h₁
      have hKm := hK.append hms
      obtain ⟨hns, this⟩ := live_typing e' hf.2 (K ++ ms) (.bind a Γ) hKm ⟨.inl h₃, hΓ.weaken _ hKm hw⟩ ⟨typing_WF h₁ hw, hw.weaken _⟩ ns' d h₂
      exact ⟨hms.append hns, by rwa [List.append_assoc] at this⟩

/-- **Every program has a description without definitions**, if its signatures have no functor fields and no type constructors. Functors may return functors. -/
theorem program_signature {e : ExpF} (he : e.FO) {ns : List Kind} {d : Den} (h : HasDen e [] .nil ns d) : ∃ D, Rep ns d D := by
  have hw := typing_WF h (K := []) trivial
  have hl := (live_typing e he [] .nil none_NoCon trivial trivial ns d h).2
  simp only [List.nil_append] at hw hl
  exact free_signature hl hw

end OneML.Principal
