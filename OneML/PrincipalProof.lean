import OneML.PrincipalFill

/-!
# Principal types: the proof

`HasTy.merge`: an overlay of typings of an expression is a typing of it, whatever valid answer is given where they differ. The proof is one induction on the
expression. The overlay of *all* typings of a program is then its principal type (`principalTypes`). There is no unification and no algorithm here.
-/

namespace OneML.Principal

open Ty

/-! ## Labels of a program -/

namespace WTy
/-- All labels, also those inside. -/
def All (L : List String) : WTy → Prop
  | path _ ls => ∀ l ∈ ls, l ∈ L
  | arr a b => a.All L ∧ b.All L
  | typ a => a.All L
  | rcd r => r.All L
  | cons l a r => l ∈ L ∧ a.All L ∧ r.All L
  | ownA _ a => a.All L
  | pathA _ _ a => a.All L
  | same _ ls => ∀ l ∈ ls, l ∈ L
  | _ => True
end WTy

def Sig.All (L : List String) (s : Sig) : Prop := (∀ l ∈ s.types, l ∈ L) ∧ s.fields.All L ∧ ∀ ls, s.rest = some ls → ∀ l ∈ ls, l ∈ L

def Exp.All (L : List String) : Exp → Prop
  | .lam e => e.All L
  | .app f e => f.All L ∧ e.All L
  | .ext e l e' => l ∈ L ∧ e.All L ∧ e'.All L
  | .drop e l | .dot e l => l ∈ L ∧ e.All L
  | .typ w => w.All L
  | .seal e s => e.All L ∧ s.All L
  | .let_ e e' => e.All L ∧ e'.All L
  | .letF s e e' => s.All L ∧ e.All L ∧ e'.All L
  | .appF _ e => e.All L
  | _ => True

section
variable {I : Type} [Nonempty I] {L : List String} {b₀ : Nat}

theorem ch {β : Type} {p : I → β → Prop} (h : ∀ i, ∃ b, p i b) : ∃ f : I → β, ∀ i, p i (f i) :=
  ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩

/-! ## What names stand for -/

def ValRel (b₀ : Nat) (L : List String) (K : List Kind) (φ : (I → Ty) → Ty) (S : I → List Kind → Ty → Prop) (S' : List Kind → Ty → Prop) : Prop :=
  ∀ ms φ', Valid L φ' (K ++ ms) b₀ → Agree L K φ φ' → ∀ t : I → Ty, (∀ i, S i (K ++ ms) (t i)) →
    (∀ i, (t i).WF (K ++ ms) .ty) ∧ S' (K ++ ms) (merge L φ' t)

/-- The bodies of type constructors are uniform. -/
def ConRel (L : List String) (K : List Kind) (φ : (I → Ty) → Ty) (C : I → List String → Ty → Prop) (C' : List String → Ty → Prop) : Prop :=
  ∀ ls (h : I → Ty), (∀ i, C i ls (h i)) → ∃ m b, (∀ i, h i = .lam m (b i)) ∧ Uni L K (some m) b .ty ∧ C' ls (.lam m (merge L φ b))

structure FctRel (b₀ : Nat) (L : List String) (K : List Kind) (φ : (I → Ty) → Ty) (arg : I → List Kind → Ty → (Nat → Ty) → Prop)
    (body : I → List Kind → List Kind → Ty → Prop) (m : Nat) (arg' : List Kind → Ty → (Nat → Ty) → Prop)
    (body' : List Kind → List Kind → Ty → Prop) (ps : List Kind) : Prop where
  arity : m = ps.length
  labels : ∀ (j : Nat) (k : Kind), ps[j]? = some k → k.In L
  arg : ∀ ms φ', Valid L φ' (K ++ ms) b₀ → Agree L K φ φ' → ∀ (a : I → Ty) (own : I → Nat → Ty), (∀ i, (a i).WF (K ++ ms) .ty) →
    (∀ i, arg i (K ++ ms) (a i) (own i)) →
    (∀ i j k, ps[j]? = some k → (own i j).WF (K ++ ms) k) ∧ arg' (K ++ ms) (merge L φ' a) (fun j => merge L φ' fun i => own i j)
  body : ∀ ms φ', Valid L φ' (K ++ ms) b₀ → Agree L K φ φ' → ∀ (ns : I → List Kind) (b : I → Ty), (∀ i, body i (K ++ ms) (ns i) (b i)) →
    ∃ n, (∀ i, ns i = n) ∧ (∀ i, (b i).WF (K ++ ms ++ ps ++ n) .ty) ∧
      ∀ φ'', Valid L φ'' (K ++ ms ++ ps ++ n) b₀ → Agree L (K ++ ms) φ' φ'' → body' (K ++ ms) n (merge L φ'' b)

inductive EntryRel (b₀ : Nat) (L : List String) (K : List Kind) (φ : (I → Ty) → Ty) (E : I → Option Entry) (E' : Option Entry) : Prop where
  | none (h : ∀ i, E i = none)
  | val (S : I → List Kind → Ty → Prop) (S' : List Kind → Ty → Prop) (C : I → List String → Ty → Prop) (C' : List String → Ty → Prop)
      (h : ∀ i, E i = some (.val (S i) (C i))) (h' : E' = some (.val S' C')) (r : ValRel b₀ L K φ S S') (rc : ConRel L K φ C C')
  | fct (arg : I → List Kind → Ty → (Nat → Ty) → Prop) (body : I → List Kind → List Kind → Ty → Prop) (m : Nat)
      (arg' : List Kind → Ty → (Nat → Ty) → Prop) (body' : List Kind → List Kind → Ty → Prop) (ps : List Kind)
      (h : ∀ i, E i = some (.fct (arg i) (body i) m)) (h' : E' = some (.fct arg' body' m)) (r : FctRel b₀ L K φ arg body m arg' body' ps)

def EnvRel (b₀ : Nat) (L : List String) (K : List Kind) (φ : (I → Ty) → Ty) (Γ : I → Env) (Γ' : Env) : Prop :=
  ∀ x : Nat, EntryRel b₀ L K φ (fun i => (Γ i)[x]?) (Γ'[x]?)

variable {K : List Kind} {φ : (I → Ty) → Ty} {Γ : I → Env} {Γ' : Env}

theorem EnvRel.later (h : EnvRel b₀ L K φ Γ Γ') {ms : List Kind} {φ' : (I → Ty) → Ty} (ha : Agree L K φ φ') : EnvRel b₀ L (K ++ ms) φ' Γ Γ' := by
  intro x
  cases h x with
  | none h => exact .none h
  | val S S' C C' h h' r rc =>
    refine .val S S' C C' h h' (fun ms' φ'' hv ha' t ht => ?_) fun ls b hb => ?_
    · rw [List.append_assoc] at *
      exact r _ φ'' hv (ha.trans ha') t ht
    · obtain ⟨m, b', e, h₁, h₂⟩ := rc ls b hb
      exact ⟨m, b', e, h₁.weaken ms, by rw [merge_uni_agree ha h₁]; exact h₂⟩
  | fct arg body m arg' body' ps h h' r =>
    refine .fct arg body m arg' body' ps h h' ⟨r.arity, r.labels, fun ms' φ'' hv ha' => ?_, fun ms' φ'' hv ha' => ?_⟩
    · have := r.arg (ms ++ ms') φ''; rw [← List.append_assoc] at this; exact this hv (ha.trans ha')
    · have := r.body (ms ++ ms') φ''; rw [← List.append_assoc] at this; exact this hv (ha.trans ha')

theorem EnvRel.cons (h : EnvRel b₀ L K φ Γ Γ') {E : I → Entry} {E' : Entry} (hE : EntryRel b₀ L K φ (fun i => some (E i)) (some E')) :
    EnvRel b₀ L K φ (fun i => E i :: Γ i) (E' :: Γ') := by
  intro x
  cases x with
  | zero => exact hE
  | succ x => exact h x

theorem mono_rel {a : I → Ty} (ha : ∀ i, (a i).WF K .ty) :
    EntryRel b₀ L K φ (fun i => some (Entry.mono (a i))) (some (Entry.mono (merge L φ a))) := by
  refine .val (fun i _ t => t = a i) (fun _ t => t = merge L φ a) (fun _ _ _ => False) (fun _ _ => False) (fun _ => rfl) rfl (fun ms φ' _ hag t ht => ?_) fun _ _ h => (h pick).elim
  have e : t = a := funext ht
  subst e
  exact ⟨fun i => (ha i).weaken ms, hag.ty ha⟩

theorem ValRel.here {S : I → List Kind → Ty → Prop} {S' : List Kind → Ty → Prop} (h : ValRel b₀ L K φ S S') (hv : Valid L φ K b₀) {t : I → Ty}
    (ht : ∀ i, S i K (t i)) : (∀ i, (t i).WF K .ty) ∧ S' K (merge L φ t) := by
  have := h [] φ (by simpa using hv) (Agree.refl K φ) t (by simpa using ht)
  simpa using this

/-! ## Written types -/

theorem merge_look_eq (hv : Valid L φ K b₀) {l : String} (hl : l ∈ L) {r t : I → Ty} {ls : List String} (hls : ∀ l ∈ ls, l ∈ L)
    (hr : ∀ i, (r i).WF K (.row ls)) (h : ∀ i, (r i).look l = some (t i)) :
    (merge L φ r).look l = some (merge L φ t) := by
  rw [merge_look φ hl fun i => by rw [h i]; rfl, look_insert]
  · simp only [fld, h, Option.getD_some]
  · refine look_of_WF (merge_WF hv _ (.row (l :: ls)) (fun l' h' => ?_) fun i => (WF_look (hr i) (h i)).2.2) List.mem_cons_self
    rcases List.mem_cons.mp h' with rfl | h'
    · exact hl
    · exact hls l' h'

theorem merge_follow (hv : Valid L φ K b₀) : ∀ (ls : List String), (∀ l ∈ ls, l ∈ L) → ∀ {u t : I → Ty}, (∀ i, (u i).WF K .ty) →
    (∀ i, (u i).follow ls = some (t i)) → (merge L φ u).follow ls = some (merge L φ t)
  | [], _, u, t, _, h => by
    have e : u = t := funext fun i => by simpa [follow] using h i
    subst e; rfl
  | l :: ls, hl, u, t, hu, h => by
    have h' : ∀ i, ∃ p : Ty × Ty, u i = .rcd p.1 ∧ p.1.look l = some p.2 ∧ p.2.follow ls = some (t i) := fun i => by
      have h := h i
      cases hui : u i with
      | rcd r =>
        rw [hui] at h; simp only [follow, Option.bind_eq_some_iff] at h
        obtain ⟨a, h₁, h₂⟩ := h; exact ⟨(r, a), rfl, h₁, h₂⟩
      | _ => rw [hui] at h; simp [follow] at h
    obtain ⟨p, hp⟩ := ch h'
    have e : u = fun i => .rcd (p i).1 := funext fun i => (hp i).1
    subst e
    have hr : ∀ i, (p i).1.WF K (.row []) := hu
    rw [merge_rcd, follow, merge_look_eq hv (hl l List.mem_cons_self) (by simp) hr fun i => (hp i).2.1]
    exact merge_follow hv ls (fun l' h => hl l' (List.mem_cons_of_mem _ h)) (fun i => (WF_look (hr i) (hp i).2.1).2.1) fun i => (hp i).2.2

theorem not_both {K : List Kind} {ls : List String} : ∀ {t : Ty}, t.WF K .ty → t.WF K (.row ls) → False
  | .con _, h, ⟨_, h', _⟩ => by simp only [WF] at h; rw [h] at h'; cases h'
  | .int, _, h | .bool, _, h | .arr _ _, _, h | .typ _, _, h | .rcd _, _, h | .app _ _, _, h => h
  | .nil, h, _ | .cons _ _ _, h, _ | .lam _ _, h, _ => h
  | .bv _ _, h, _ => by cases h.1

theorem not_both₂ {K : List Kind} {ls : List String} {o : Option Nat} : ∀ {t : Ty}, t.WF K .ty o → t.WF K (.row ls) o → False
  | .con _, h, ⟨_, h', _⟩ => by simp only [WF] at h; rw [h] at h'; cases h'
  | .int, _, h | .bool, _, h | .arr _ _, _, h | .typ _, _, h | .rcd _, _, h | .app _ _, _, h => h
  | .nil, h, _ | .cons _ _ _, h, _ | .lam _ _, h, _ => h
  | .bv _ _, _, h => h

theorem without_merge (hv : Valid L φ K b₀) : ∀ (ls : List String) {r : I → Ty} {ls₀ : List String}, (∀ l ∈ ls, l ∈ L) → (∀ l ∈ ls₀, l ∈ L) → ls.Nodup →
    (∀ i, (r i).WF K (.row ls₀)) → (∀ l ∈ ls, ∀ i, ((r i).look l).isSome) → merge L φ (fun i => (r i).without ls) = (merge L φ r).without ls
  | [], r, _, _, _, _, _, _ => by simp only [without_nil]
  | l :: ls, r, ls₀, hL, hL₀, hn, hw, h => by
    have hl := hL l List.mem_cons_self
    have hw' := fun i => (WF_look (hw i) (fld_eq (h l List.mem_cons_self i))).2.2
    have hL' : ∀ l' ∈ l :: ls₀, l' ∈ L := fun l' h' => by
      rcases List.mem_cons.mp h' with rfl | h'
      · exact hl
      · exact hL₀ l' h'
    have hn' := List.nodup_cons.mp hn
    have ih := without_merge hv ls (r := fun i => (r i).without [l]) (fun l' h' => hL l' (List.mem_cons_of_mem _ h')) hL' hn'.2 hw' fun l' h' i => by
      rw [look_without, ite_eq_right (by simpa using fun e : l' = l => hn'.1 (e ▸ h'))]; exact h l' (List.mem_cons_of_mem _ h') i
    have e : ∀ t : Ty, t.without (l :: ls) = (t.without [l]).without ls := fun t => by rw [without_without]; rfl
    simp only [e] at ih ⊢
    rw [ih, merge_look φ hl (h l List.mem_cons_self),
      without_insert (look_of_WF (merge_WF hv _ (.row (l :: ls₀)) hL' hw') List.mem_cons_self)]

theorem look_insert_isSome' (l : String) (a : Ty) : ∀ x : Ty, ((x.insert l a).look l).isSome := fun x => (look_insert_self l a x).elim (fun h => by rw [h]; rfl) fun h => by
  cases hn : x.look l with
  | none => rw [look_insert hn]; rfl
  | some b =>
    clear h
    induction x with
    | cons m c x _ ih =>
      by_cases h₁ : l < m
      · simp [Ty.insert, h₁, look]
      · by_cases h₂ : l = m
        · subst h₂; simp [Ty.insert, h₁, look]
        · simp only [Ty.insert, h₁, ite_false, look, h₂]; exact ih (by simpa [look, h₂] using hn)
    | _ => cases hn

theorem WF_without {K : List Kind} : ∀ (ls : List String) {r : Ty} {ls₀ : List String}, ls.Nodup → r.WF K (.row ls₀) → (∀ l ∈ ls, (r.look l).isSome) → (r.without ls).WF K (.row ls₀)
  | [], _, _, _, h, _ => by rw [without_nil]; exact h
  | l :: ls, r, ls₀, hn, hw, h => by
    have hn := List.nodup_cons.mp hn
    have hw' := (WF_look hw (fld_eq (h l List.mem_cons_self))).2.2
    rw [show r.without (l :: ls) = (r.without [l]).without ls by rw [without_without]; rfl]
    exact WF_without ls hn.2 (hw'.mono_row fun _ h => List.mem_cons_of_mem _ h) fun l' h' => by
      rw [look_without, ite_eq_right (by simpa using fun e : l' = l => hn.1 (e ▸ h'))]; exact h l' (List.mem_cons_of_mem _ h')

/-- `...x` for a family of environments -/
theorem RestIs_merge (hΓ : EnvRel b₀ L K φ Γ Γ') (hv : Valid L φ K b₀) {x : Nat} {ls : List String} (hL : ∀ l ∈ ls, l ∈ L) {t : I → Ty} (h : ∀ i, RestIs K (Γ i) x ls (t i)) :
    (∀ i, (t i).WF K (.row [])) ∧ RestIs K Γ' x ls (merge L φ t) := by
  have hn := (h pick).1
  cases hΓ x with
  | none h' => obtain ⟨_, _, _, _, h, _⟩ := h pick; rw [h' pick] at h; cases h
  | fct arg body m arg' body' _ h' _ _ => obtain ⟨_, _, _, _, h, _⟩ := h pick; rw [h' pick] at h; cases h
  | val S S' _ C' h₁ h₂ r _ =>
    have : ∀ i, ∃ u, S i K (.rcd u) ∧ (∀ l ∈ ls, (u.look l).isSome) ∧ t i = u.without ls := fun i => by
      obtain ⟨_, S₀, _, u, h, h'⟩ := h i
      rw [h₁ i] at h; cases h; exact ⟨u, h'⟩
    obtain ⟨u, hu⟩ := ch this
    obtain ⟨hw, hs⟩ := r.here hv fun i => (hu i).1
    have hw : ∀ i, (u i).WF K (.row []) := hw
    obtain rfl : t = fun i => (u i).without ls := funext fun i => (hu i).2.2
    have e := without_merge hv ls (ls₀ := []) hL (by simp) hn hw fun l hl i => (hu i).2.1 l hl
    refine ⟨fun i => WF_without ls hn (hw i) (hu i).2.1, hn, S', C', merge L φ u, h₂, by rw [← merge_rcd]; exact hs, fun l hl => ?_, e⟩
    rw [merge_look φ (hL l hl) fun i => (hu i).2.1 l hl]; exact look_insert_isSome' _ _ _

/-- The meaning of a written type. Types may use constants after those of the environment, for the signature's own abstract types. -/
theorem Is_merge (hΓ : EnvRel b₀ L K φ Γ Γ') (hv : Valid L φ K b₀) {ps : List Kind} {φ' : (I → Ty) → Ty} (hv' : Valid L φ' (K ++ ps) b₀) (hag : Agree L K φ φ')
    {own : I → Nat → Ty} {o : Option Nat} (hown : ∀ j, Nice L (K ++ ps) fun i => own i j) : ∀ (w : WTy) {t : I → Ty} {k : Kind}, w.All L → k.In L → (∀ i, (t i).WF (K ++ ps) k o) →
      (∀ i, w.Is K (Γ i) (own i) (t i) (K ++ ps) o) → Uni L (K ++ ps) o t k ∧ w.Is K Γ' (fun j => merge L φ' fun i => own i j) (merge L φ' t) (K ++ ps) o
  | .int, t, _, _, hk, hw, h => by obtain rfl : t = fun _ => .int := funext h; exact ⟨.atom _ _ trivial hk (hw pick), merge_atom φ' trivial⟩
  | .bool, t, _, _, hk, hw, h => by obtain rfl : t = fun _ => .bool := funext h; exact ⟨.atom _ _ trivial hk (hw pick), merge_atom φ' trivial⟩
  | .nil, t, _, _, hk, hw, h => by obtain rfl : t = fun _ => .nil := funext h; exact ⟨.atom _ _ trivial hk (hw pick), merge_atom φ' trivial⟩
  | .bv m j, t, _, _, hk, hw, h => by obtain rfl : t = fun _ => .bv m j := funext h; exact ⟨.atom _ _ trivial hk (hw pick), merge_atom φ' trivial⟩
  | .own j, t, k, _, hk, hw, h => by
    obtain rfl : t = fun i => own i j := funext h
    refine ⟨?_, rfl⟩
    rcases hown j with ⟨c, hc⟩ | ⟨m, b, hb, _⟩ | ⟨k', hk', hw'⟩
    · have hc : ∀ i, own i j = .con c := hc
      have := hw pick
      simp only [hc] at this ⊢; exact .atom _ _ trivial hk this
    · have hb : ∀ i, own i j = .lam m (b i) := hb
      have := hw pick; simp only [hb] at this; cases k <;> first | exact this.elim | exact hk.elim
    · exact Uni.closed _ k hk fun i => (hw i).tighten (hw' i).not_uses
  | .ownA j a, t, k, hL, hk, hw, h => by
    obtain ⟨u, hu⟩ := ch h
    obtain rfl : t = fun i => (own i j).appTy (u i) := funext fun i => (hu i).1
    obtain ⟨h₁, h₂⟩ := Is_merge hΓ hv hv' hag hown a hL (k := .ty) trivial (fun i => (hu i).2.2.1) fun i => (hu i).2.2.2
    have hw₁ := merge_uni hv' h₁
    have hs := fun i => (hu i).2.1
    rcases hown j with ⟨c, hc⟩ | ⟨m, b, hb, hub⟩ | ⟨k', hk', hw'⟩
    · have hc : ∀ i, own i j = .con c := hc
      have e : (fun i => (own i j).appTy (u i)) = fun i => .app c (u i) := funext fun i => by rw [hc i]; rfl
      have e' : merge L φ' (fun i => own i j) = .con c := by simp only [hc]; exact merge_atom φ' trivial
      simp only [hc] at hs
      obtain ⟨m, hm, hsw⟩ := hs pick
      have hs' : ∀ i, (u i).Shape m := fun i => WTy.Is_shape hsw (hu i).2.2.2
      have hwc := hw pick
      simp only [hc, appTy] at hwc
      rw [e, merge_app]
      cases k with
      | ty => exact ⟨.app _ _ (fun i => ⟨m, hm, hs' i⟩) h₁, _, by show _ = (merge L φ' fun i => own i j).appTy _; rw [e']; rfl, ⟨m, by show (merge L φ' fun i => own i j).WF _ _; rw [e']; exact hm, hsw⟩, hw₁, h₂⟩
      | row _ | con _ => exact hwc.elim
    · have hb : ∀ i, own i j = .lam m (b i) := hb
      simp only [hb] at hs
      have hsw : a.Shape m := by obtain ⟨m', h, h'⟩ := hs pick; obtain ⟨rfl, _⟩ := h; exact h'
      have hs' : ∀ i, (u i).Shape m := fun i => WTy.Is_shape hsw (hu i).2.2.2
      have e : (fun i => (own i j).appTy (u i)) = fun i => (b i).inst (u i) := funext fun i => by rw [hb i]; rfl
      have e' : merge L φ' (fun i => own i j) = .lam m (merge L φ' b) := by simp only [hb]; exact merge_lam φ' m b
      have hi := hub.inst h₁ hs'
      have hwc := hw pick
      simp only [hb, appTy] at hwc
      rw [e, merge_inst hv' hub h₁ hs']
      refine ⟨?_, _, by show _ = (merge L φ' fun i => own i j).appTy _; rw [e']; rfl, ⟨m, by show (merge L φ' fun i => own i j).WF _ _; rw [e']; exact ⟨rfl, merge_uni hv' hub⟩, hsw⟩, hw₁, h₂⟩
      cases k with
      | ty => exact hi
      | row ls => exact (not_both₂ (hi.wf pick) hwc).elim
      | con _ => exact hk.elim
    · exfalso
      obtain ⟨m, hm, _⟩ := hs pick
      have hw' := hw' pick
      simp only at hw'
      generalize own pick j = o at hm hw'
      cases o with
      | con c =>
        cases k' with
        | ty => have hm : (K ++ ps)[c]? = _ := hm; rw [show (K ++ ps)[c]? = _ from hw'] at hm; cases hm
        | row _ => obtain ⟨_, hw', _⟩ := hw'; rw [show (K ++ ps)[c]? = _ from hm] at hw'; cases hw'
        | con _ => exact hk'
      | lam _ b => cases k' <;> first | exact hw' | exact hk'
      | _ => exact hm
  | .pathA x ls a, t, k, hL, hk, hw, h => by
    cases hΓ x with
    | none h' => obtain ⟨S, C, m, b, u, h, _⟩ := h pick; rw [h' pick] at h; cases h
    | fct arg body m₀ arg' body' _ h' _ _ => obtain ⟨S, C, m, b, u, h, _⟩ := h pick; rw [h' pick] at h; cases h
    | val S S' C C' h₁ h₂ r rc =>
      have : ∀ i, ∃ p : Ty × Ty × Nat, C i ls (.lam p.2.2 p.1) ∧ t i = p.1.inst p.2.1 ∧ a.Shape p.2.2 ∧ p.2.1.WF (K ++ ps) .ty o ∧ a.Is K (Γ i) (own i) p.2.1 (K ++ ps) o := fun i => by
        obtain ⟨S₀, C₀, m, b, u, h, h'⟩ := h i
        rw [h₁ i] at h; cases h; exact ⟨(b, u, m), h'⟩
      obtain ⟨p, hp⟩ := ch this
      obtain rfl : t = fun i => (p i).1.inst (p i).2.1 := funext fun i => (hp i).2.1
      obtain ⟨m, b, hb, hu, hc⟩ := rc ls _ fun i => (hp i).1
      have hsw : a.Shape m := by have := (hp pick).2.2.1; rwa [(Ty.lam.inj (hb pick)).1] at this
      have hs : ∀ i, (p i).2.1.Shape m := fun i => WTy.Is_shape hsw (hp i).2.2.2.2
      obtain rfl : (fun i => (p i).1) = b := funext fun i => (Ty.lam.inj (hb i)).2
      obtain ⟨h₃, h₄⟩ := Is_merge hΓ hv hv' hag hown a hL (k := .ty) trivial (fun i => (hp i).2.2.2.1) fun i => (hp i).2.2.2.2
      have hi := (hu.weaken ps).inst h₃ hs
      refine ⟨?_, S', C', m, _, _, h₂, by rw [← merge_uni_agree hag hu] at hc; exact hc, merge_inst hv' (hu.weaken ps) h₃ hs, hsw, merge_uni hv' h₃, h₄⟩
      cases k with
      | ty => exact hi
      | row ls => exact (not_both₂ (hi.wf pick) (hw pick)).elim
      | con _ => exact hk.elim
  | .path x ls, t, k, hL, hk, hw, h => by
    cases hΓ x with
    | none h' => obtain ⟨S, _, u, h, _⟩ := h pick; rw [h' pick] at h; cases h
    | fct arg body m arg' body' _ h' _ _ => obtain ⟨S, _, u, h, _⟩ := h pick; rw [h' pick] at h; cases h
    | val S S' _ _ h₁ h₂ r _ =>
      have : ∀ i, ∃ u, S i K u ∧ u.follow ls = some (.typ (t i)) := fun i => by
        obtain ⟨S₀, _, u, h, h', h''⟩ := h i
        rw [h₁ i] at h; cases h; exact ⟨u, h', h''⟩
      obtain ⟨u, hu⟩ := ch this
      have hw₀ := hw
      obtain ⟨hw, hs⟩ := r.here hv fun i => (hu i).1
      have ht := merge_follow hv ls hL hw fun i => (hu i).2
      have hwt : ∀ i, (t i).WF K .ty := by
        have : ∀ (ls : List String) (u t : Ty), u.WF K .ty → u.follow ls = some t → t.WF K .ty := by
          intro ls
          induction ls with
          | nil => intro u t h h'; simp only [follow, Option.some.injEq] at h'; exact h' ▸ h
          | cons l ls ih =>
            intro u t h h'
            cases u with
            | rcd r =>
              simp only [follow, Option.bind_eq_some_iff] at h'
              obtain ⟨a, h₁, h₂⟩ := h'
              exact ih a t (WF_look (ls := []) h h₁).2.1 h₂
            | _ => simp [follow] at h'
        exact fun i => this ls _ (.typ (t i)) (hw i) (hu i).2
      exact ⟨Uni.closed _ k hk fun i => (hw₀ i).tighten (hwt i).not_uses, S', _, _, h₂, hs, by rw [ht, merge_typ, hag.ty hwt]⟩
  | .same x ls, t, k, hL, hk, hw, h => by
    obtain ⟨hwt, h'⟩ := RestIs_merge hΓ hv hL h
    have hk' : ∃ ls', k = .row ls' := by
      cases k with
      | row ls' => exact ⟨_, rfl⟩
      | ty => exact (not_both₂ (hw pick) ((hwt pick).weaken ps).relax).elim
      | con _ => exact hk.elim
    obtain ⟨ls', rfl⟩ := hk'
    refine ⟨Uni.closed _ _ hk fun i => (hw i).tighten (hwt i).not_uses, ?_⟩
    show RestIs K Γ' x ls (merge L φ' t)
    rw [hag t (.row []) (by simp [Kind.In]) hwt]; exact h'
  | .arr a b, t, k, hL, _, hw, h => by
    have : ∀ i, ∃ p : Ty × Ty, t i = .arr p.1 p.2 ∧ a.Is K (Γ i) (own i) p.1 (K ++ ps) o ∧ b.Is K (Γ i) (own i) p.2 (K ++ ps) o := fun i => by
      obtain ⟨t₁, t₂, h⟩ := h i; exact ⟨(t₁, t₂), h⟩
    obtain ⟨p, hp⟩ := ch this
    have e : t = fun i => .arr (p i).1 (p i).2 := funext fun i => (hp i).1
    subst e
    cases k with
    | ty =>
      have h₁ := Is_merge hΓ hv hv' hag hown a hL.1 (k := .ty) trivial (fun i => (hw i).1) fun i => (hp i).2.1
      have h₂ := Is_merge hΓ hv hv' hag hown b hL.2 (k := .ty) trivial (fun i => (hw i).2) fun i => (hp i).2.2
      exact ⟨.arr _ _ h₁.1 h₂.1, _, _, merge_arr φ' _ _, h₁.2, h₂.2⟩
    | row _ | con _ => exact (hw pick).elim
  | .typ a, t, k, hL, _, hw, h => by
    obtain ⟨p, hp⟩ := ch h
    have e : t = fun i => .typ (p i) := funext fun i => (hp i).1
    subst e
    cases k with
    | ty => have h₁ := Is_merge hΓ hv hv' hag hown a (t := p) hL (k := .ty) trivial hw fun i => (hp i).2; exact ⟨.typ _ h₁.1, _, merge_typ φ' _, h₁.2⟩
    | row _ | con _ => exact (hw pick).elim
  | .rcd r, t, k, hL, _, hw, h => by
    obtain ⟨p, hp⟩ := ch h
    have e : t = fun i => .rcd (p i) := funext fun i => (hp i).1
    subst e
    cases k with
    | ty => have h₁ := Is_merge hΓ hv hv' hag hown r (t := p) hL (k := .row []) (by simp [Kind.In]) hw fun i => (hp i).2; exact ⟨.rcd _ h₁.1, _, merge_rcd φ' _, h₁.2⟩
    | row _ | con _ => exact (hw pick).elim
  | .cons l a r, t, k, hL, hk, hw, h => by
    have : ∀ i, ∃ p : Ty × Ty, t i = p.2.insert l p.1 ∧ a.Is K (Γ i) (own i) p.1 (K ++ ps) o ∧ r.Is K (Γ i) (own i) p.2 (K ++ ps) o := fun i => by
      obtain ⟨t₁, t₂, h⟩ := h i; exact ⟨(t₁, t₂), h⟩
    obtain ⟨p, hp⟩ := ch this
    have e : t = fun i => (p i).2.insert l (p i).1 := funext fun i => (hp i).1
    subst e
    obtain ⟨ls, rfl⟩ : ∃ ls, k = .row ls := by
      refine kind_of_look (hw pick) (l := l) ?_
      rcases look_insert_self l (p pick).1 (p pick).2 with h | h
      · rw [h]; rfl
      · by_cases h' : ((p pick).2.look l) = none
        · rw [look_insert h']; rfl
        · have := look_insert_self l (p pick).1 (p pick).2
          cases k with
          | ty | con _ =>
            have hc : ∀ (r : Ty), ∃ m c r', r.insert l (p pick).1 = .cons m c r' := fun r => by
              cases r with
              | cons m c r => by_cases h : l < m <;> simp [Ty.insert, h]
              | _ => simp [Ty.insert]
            obtain ⟨_, _, _, hc⟩ := hc (p pick).2
            have := hw pick; simp only [hc] at this; exact this.elim
          | row ls => exact absurd (look_of_WF (WF_of_insert (hw pick)).2.2 List.mem_cons_self) h'
    have hi := fun i => WF_of_insert (hw i)
    have h₁ := Is_merge hΓ hv hv' hag hown a hL.2.1 (k := .ty) trivial (fun i => (hi i).2.1) fun i => (hp i).2.1
    have h₂ := Is_merge hΓ hv hv' hag hown r hL.2.2 (k := .row (l :: ls)) (in_cons hL.1 hk) (fun i => (hi i).2.2) fun i => (hp i).2.2
    exact ⟨.row _ _ _ _ hL.1 (hi pick).1 h₂.1 h₁.1, _, _, merge_insert φ' hL.1 fun i => look_of_WF (hi i).2.2 List.mem_cons_self, h₁.2, h₂.2⟩

/-- The same for types in the scope of the environment, without the parameter of a constructor -/
theorem Is_here (hΓ : EnvRel b₀ L K φ Γ Γ') (hv : Valid L φ K b₀) {own : I → Nat → Ty} (hown : ∀ j, Nice L K fun i => own i j) (w : WTy) {t : I → Ty} {k : Kind}
    (hL : w.All L) (hk : k.In L) {o : Option Nat} (hw : ∀ i, (t i).WF K k o) (h : ∀ i, w.Is K (Γ i) (own i) (t i) K o) :
    Uni L K o t k ∧ w.Is K Γ' (fun j => merge L φ fun i => own i j) (merge L φ t) K o := by
  have e : K ++ [] = K := List.append_nil K
  have := Is_merge (ps := []) hΓ hv (by rw [e]; exact hv) (Agree.refl K φ) (by rw [e]; exact hown) w hL hk (t := t)
    (fun i => by rw [e]; exact hw i) (by rw [e]; exact h)
  rwa [e] at this

theorem Row_merge (hΓ : EnvRel b₀ L K φ Γ Γ') (hv : Valid L φ K b₀) {ps : List Kind} {φ' : (I → Ty) → Ty} (hv' : Valid L φ' (K ++ ps) b₀) (hag : Agree L K φ φ')
    {own : I → Nat → Ty} (hown : ∀ j, Nice L (K ++ ps) fun i => own i j) {tail : I → Ty} : ∀ (w : WTy) {t : I → Ty} {ls : List String}, w.All L → (∀ i, (t i).WF (K ++ ps) (.row ls)) →
      (∀ i, w.Row K (Γ i) (own i) (tail i) (t i) (K ++ ps)) → w.Row K Γ' (fun j => merge L φ' fun i => own i j) (merge L φ' tail) (merge L φ' t) (K ++ ps)
  | .cons l a r, t, ls, hL, hw, h => by
    have : ∀ i, ∃ p : Ty × Ty, t i = p.2.insert l p.1 ∧ a.Is K (Γ i) (own i) p.1 (K ++ ps) ∧ r.Row K (Γ i) (own i) (tail i) p.2 (K ++ ps) := fun i => by
      obtain ⟨t₁, t₂, h⟩ := h i; exact ⟨(t₁, t₂), h⟩
    obtain ⟨p, hp⟩ := ch this
    have e : t = fun i => (p i).2.insert l (p i).1 := funext fun i => (hp i).1
    subst e
    have hi := fun i => WF_of_insert (hw i)
    exact ⟨_, _, merge_insert φ' hL.1 fun i => look_of_WF (hi i).2.2 List.mem_cons_self,
      (Is_merge hΓ hv hv' hag hown a hL.2.1 (k := .ty) trivial (fun i => (hi i).2.1) fun i => (hp i).2.1).2,
      Row_merge hΓ hv hv' hag hown r hL.2.2 (fun i => (hi i).2.2) fun i => (hp i).2.2⟩
  | .same x ls, t, _, hL, hw, h => by
    have ht : tail = fun _ => .nil := funext fun i => (h i).1
    subst ht
    obtain ⟨hwt, h'⟩ := RestIs_merge hΓ hv hL fun i => (h i).2
    refine ⟨merge_atom φ' trivial, ?_⟩
    rw [hag t (.row []) (by simp [Kind.In]) hwt]; exact h'
  | .int, t, _, _, _, h | .bool, t, _, _, _, h | .own _, t, _, _, _, h | .path _ _, t, _, _, _, h | .arr _ _, t, _, _, _, h
  | .typ _, t, _, _, _, h | .rcd _, t, _, _, _, h | .nil, t, _, _, _, h
  | .ownA _ _, t, _, _, _, h | .pathA _ _ _, t, _, _, _, h | .bv _ _, t, _, _, _, h => by rw [show t = tail from funext h]; rfl

theorem Fits_labels {Γ : Env} {own : Nat → Ty} : ∀ (w : WTy) {r : Ty}, w.Fits K Γ own r → ∀ l ∈ w.labels, (r.look l).isSome
  | .cons l' a w, r, ⟨⟨t, h, _⟩, h'⟩, l, hl => by
    rcases List.mem_cons.mp hl with rfl | hl
    · rw [h]; rfl
    · exact Fits_labels w h' l hl
  | .int, _, _, _, h | .bool, _, _, _, h | .own _, _, _, _, h | .path _ _, _, _, _, h | .arr _ _, _, _, _, h | .typ _, _, _, _, h
  | .rcd _, _, _, _, h | .nil, _, _, _, h => by simp [WTy.labels] at h

theorem labels_all : ∀ {w : WTy}, w.All L → ∀ l ∈ w.labels, l ∈ L
  | .cons l' a w, h, l, hl => by
    rcases List.mem_cons.mp hl with rfl | hl
    · exact h.1
    · exact labels_all h.2.2 l hl
  | .int, _, _, h | .bool, _, _, h | .own _, _, _, h | .path _ _, _, _, h | .arr _ _, _, _, h | .typ _, _, _, h
  | .rcd _, _, _, h | .nil, _, _, h => by simp [WTy.labels] at h

theorem same_all : ∀ {w : WTy}, w.All L → ∀ {x ls}, w.same? = some (x, ls) → ∀ l ∈ ls, l ∈ L
  | .cons _ _ w, h, _, _, e => same_all (w := w) h.2.2 e
  | .same _ _, h, _, _, e => by cases e; exact h
  | .int, _, _, _, e | .bool, _, _, _, e | .own _, _, _, _, e | .path _ _, _, _, _, e | .arr _ _, _, _, _, e | .typ _, _, _, _, e | .rcd _, _, _, _, e | .nil, _, _, _, e
  | .ownA _ _, _, _, _, e | .pathA _ _ _, _, _, _, e | .bv _ _, _, _, _, e => by cases e

theorem Ends_merge (hΓ : EnvRel b₀ L K φ Γ Γ') (hv : Valid L φ K b₀) {w : WTy} (hw : w.All L) {ls₀ : List String} (hL : ∀ l ∈ ls₀, l ∈ L) {t : I → Ty} (hwt : ∀ i, (t i).WF K (.row []))
    (hs : ∀ l ∈ ls₀, ∀ i, ((t i).look l).isSome) (h : ∀ i, w.Ends K (Γ i) ls₀ (t i)) : w.Ends K Γ' ls₀ (merge L φ t) := fun x ls e => by
  have hn := (h pick x ls e).1
  rw [← without_merge hv ls₀ (ls₀ := []) hL (by simp) hn hwt hs]
  exact ⟨hn, (RestIs_merge hΓ hv (same_all hw e) fun i => (h i x ls e).2).2⟩

theorem Fits_merge (hΓ : EnvRel b₀ L K φ Γ Γ') (hv : Valid L φ K b₀) {own : I → Nat → Ty} (hown : ∀ j, Nice L K fun i => own i j) : ∀ (w : WTy) {t : I → Ty} {k : Kind}, w.All L →
    k.In L → (∀ i, (t i).WF K k) →
      (∀ i, w.Fits K (Γ i) (own i) (t i)) → w.Fits K Γ' (fun j => merge L φ fun i => own i j) (merge L φ t)
  | .arr a b, t, k, hL, _, hw, h => by
    have : ∀ i, ∃ p : Ty × Ty, t i = .arr p.1 p.2 ∧ a.Is K (Γ i) (own i) p.1 ∧ b.Fits K (Γ i) (own i) p.2 := fun i => by
      obtain ⟨t₁, t₂, h⟩ := h i; exact ⟨(t₁, t₂), h⟩
    obtain ⟨p, hp⟩ := ch this
    have e : t = fun i => .arr (p i).1 (p i).2 := funext fun i => (hp i).1
    subst e
    cases k with
    | ty =>
      exact ⟨_, _, merge_arr φ _ _, (Is_here hΓ hv hown a hL.1 (k := .ty) trivial (fun i => (hw i).1) fun i => (hp i).2.1).2,
        Fits_merge hΓ hv hown b hL.2 (k := .ty) (by simp [Kind.In]) (fun i => (hw i).2) fun i => (hp i).2.2⟩
    | row _ | con _ => exact (hw pick).elim
  | .rcd r, t, k, hL, _, hw, h => by
    obtain ⟨p, hp⟩ := ch h
    have e : t = fun i => .rcd (p i) := funext fun i => (hp i).1
    subst e
    cases k with
    | ty => exact ⟨_, merge_rcd φ _, Fits_merge hΓ hv hown r hL (k := .row []) (by simp [Kind.In]) hw fun i => (hp i).2.1,
        Ends_merge (w := r) hΓ hv hL (labels_all (w := r) hL) hw (fun l hl i => Fits_labels r (hp i).2.1 l hl) fun i => (hp i).2.2⟩
    | row _ | con _ => exact (hw pick).elim
  | .nil, _, _, _, _, _, _ | .same _ _, _, _, _, _, _, _ => trivial
  | .cons l a r, t, k, hL, hk, hw, h => by
    obtain ⟨p, hp⟩ := ch fun i => (h i).1
    obtain ⟨ls, rfl⟩ := kind_of_look (hw pick) (by rw [(hp pick).1]; rfl)
    exact ⟨⟨_, merge_look_eq hv hL.1 hk hw fun i => (hp i).1, Fits_merge hΓ hv hown a hL.2.1 (k := .ty) (by simp [Kind.In])
      (fun i => (WF_look (hw i) (hp i).1).2.1) fun i => (hp i).2⟩, Fits_merge hΓ hv hown r hL.2.2 hk hw fun i => (h i).2⟩
  | .int, _, _, hL, hk, hw, h => (Is_here hΓ hv hown .int hL hk hw h).2
  | .bool, _, _, hL, hk, hw, h => (Is_here hΓ hv hown .bool hL hk hw h).2
  | .own j, _, _, hL, hk, hw, h => (Is_here hΓ hv hown (.own j) hL hk hw h).2
  | .path x ls, _, _, hL, hk, hw, h => (Is_here hΓ hv hown (.path x ls) hL hk hw h).2
  | .typ a, _, _, hL, hk, hw, h => (Is_here hΓ hv hown (.typ a) hL hk hw h).2
  | .ownA j a, _, _, hL, hk, hw, h => (Is_here hΓ hv hown (.ownA j a) hL hk hw h).2
  | .pathA x ls a, _, _, hL, hk, hw, h => (Is_here hΓ hv hown (.pathA x ls a) hL hk hw h).2
  | .bv m j, _, _, hL, hk, hw, h => (Is_here hΓ hv hown (.bv m j) hL hk hw h).2

/-! ## Signatures -/

theorem typeFields_merge {φ : (I → Ty) → Ty} {own : I → Nat → Ty} {K : List Kind} : ∀ (ts : List String) (n : Nat) {r : I → Ty} {ls : List String}, (∀ l ∈ ts, l ∈ L) →
    (∀ i, (Sig.typeFields (own i) ts n (r i)).WF K (.row ls)) →
    merge L φ (fun i => Sig.typeFields (own i) ts n (r i)) = Sig.typeFields (fun j => merge L φ fun i => own i j) ts n (merge L φ r) ∧
      ∃ ls', ∀ i, (r i).WF K (.row ls')
  | [], _, _, ls, _, h => ⟨rfl, ls, h⟩
  | l :: ts, n, r, ls, hl, h => by
    have hi := fun i => WF_of_insert (h i)
    obtain ⟨h₁, h₂⟩ := typeFields_merge ts (n + 1) (fun l' h' => hl l' (List.mem_cons_of_mem _ h')) fun i => (hi i).2.2
    refine ⟨?_, h₂⟩
    simp only [Sig.typeFields]
    rw [merge_insert φ (hl l List.mem_cons_self) fun i => look_of_WF (hi i).2.2 List.mem_cons_self, h₁, merge_typ]

theorem Self_merge (hΓ : EnvRel b₀ L K φ Γ Γ') (hv : Valid L φ K b₀) {ps : List Kind} {φ' : (I → Ty) → Ty} (hv' : Valid L φ' (K ++ ps) b₀) (hag : Agree L K φ φ') {s : Sig} (hs : s.All L)
    {p : I → Ty} (hw : ∀ i, (p i).WF (K ++ ps) .ty) (h : ∀ i, s.Self K (Γ i) (fun j => .con (K.length + j)) (p i) (K ++ ps)) :
    s.Self K Γ' (fun j => .con (K.length + j)) (merge L φ' p) (K ++ ps) := by
  obtain ⟨r, hr⟩ := ch h
  have e : p = fun i => .rcd (Sig.typeFields (fun j => .con (K.length + j)) s.types 0 (r i)) := funext fun i => (hr i).2
  subst e
  obtain ⟨h₁, ls, h₂⟩ := typeFields_merge (φ := φ') (own := fun _ j => .con (K.length + j)) s.types 0 (ls := []) hs.1 hw
  have ho : (fun j => merge L φ' fun _ : I => Ty.con (K.length + j)) = fun j => .con (K.length + j) := funext fun j => merge_atom φ' trivial
  refine ⟨merge L φ' r, ?_, by rw [merge_rcd, h₁, ho]⟩
  have := Row_merge hΓ hv hv' hag (own := fun _ j => .con (K.length + j)) (fun j => .inl ⟨_, fun _ => rfl⟩) (tail := fun _ => if s.rest.isSome then .con (K.length + s.types.length) else .nil) s.fields hs.2.1 h₂ fun i => (hr i).1
  rw [ho, merge_atom φ' (by split <;> trivial)] at this
  exact this

theorem kinds_all {s : Sig} (hs : s.All L) : ∀ (j : Nat) (k : Kind), s.kinds[j]? = some k → k.In L := by
  intro j k hj
  rcases List.mem_append.mp (List.mem_of_getElem? hj) with h | h
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; trivial
  · cases hrest : s.rest with
    | none => simp [hrest] at h
    | some ls =>
      simp only [hrest, List.mem_singleton] at h; subst h; intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · rcases List.mem_append.mp hl with hl | hl
        · exact hs.1 l hl
        · exact labels_all hs.2.1 l hl
      · exact hs.2.2 ls hrest l hl

theorem Match_merge (hΓ : EnvRel b₀ L K φ Γ Γ') (hv : Valid L φ K b₀) {s : Sig} (hs : s.All L) (hs' : s.WF) {a : I → Ty} {own : I → Nat → Ty}
    (hw : ∀ i, (a i).WF K .ty) (h : ∀ i, s.Match K (Γ i) (a i) (own i)) :
    (∀ i j k, s.kinds[j]? = some k → (own i j).WF K k) ∧ ((∀ j, Nice L K fun i => own i j) → s.Match K Γ' (merge L φ a) (fun j => merge L φ fun i => own i j)) := by
  obtain ⟨r, hr⟩ := ch h
  have e : a = fun i => .rcd (r i) := funext fun i => (hr i).1
  subst e
  have hwr : ∀ i, (r i).WF K (.row []) := hw
  constructor
  · intro i j k hj
    obtain ⟨_, h₁, _, h₃, _⟩ := hr i
    unfold Sig.kinds at hj
    by_cases hlt : j < s.types.length
    · rw [List.getElem?_append_left (by simpa using hlt)] at hj
      have hj : k = .ty := by simp [hlt] at hj; exact hj.symm
      subst hj
      exact (WF_look (hwr i) (h₁ j _ (List.getElem?_eq_getElem hlt))).2.1
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hlt)] at hj
      cases hrest : s.rest with
      | none => simp [hrest] at hj
      | some ls =>
        simp only [hrest, List.length_map] at hj
        have hj₀ : j - s.types.length = 0 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
        rw [hj₀] at hj; simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
        have : j = s.types.length := by omega
        subst this
        obtain ⟨h₄, h₅⟩ := h₃ ls hrest
        rw [h₄]; exact h₅
  · intro hown
    refine ⟨merge L φ r, merge_rcd φ r, fun j l hj => ?_, ?_, fun ls hrest => ?_, ?_⟩
    rotate_right
    · exact Ends_merge hΓ hv hs.2.1 (fun l hl => (List.mem_append.mp hl).elim (hs.1 l) (labels_all hs.2.1 l)) hwr (fun l hl i => by
        rcases List.mem_append.mp hl with hl | hl
        · obtain ⟨j, hj⟩ := List.getElem?_of_mem hl; rw [(hr i).2.1 j l hj]; rfl
        · exact Fits_labels s.fields (hr i).2.2.1 l hl) fun i => (hr i).2.2.2.2
    · rw [merge_look_eq hv (hs.1 l (List.mem_of_getElem? hj)) (by simp) hwr fun i => (hr i).2.1 j l hj, merge_typ]
    · exact Fits_merge hΓ hv hown s.fields hs.2.1 (k := .row []) (by simp [Kind.In]) hwr fun i => (hr i).2.2.1
    · have hlab : ∀ l ∈ s.labels, l ∈ L := fun l hl => by
        rcases List.mem_append.mp hl with hl | hl
        · exact hs.1 l hl
        · exact labels_all hs.2.1 l hl
      have e := without_merge hv s.labels (ls₀ := []) hlab (by simp) hs' hwr fun l hl i => by
        rcases List.mem_append.mp hl with hl | hl
        · obtain ⟨j, hj⟩ := List.getElem?_of_mem hl
          rw [(hr i).2.1 j l hj]; rfl
        · exact Fits_labels s.fields (hr i).2.2.1 l hl
      refine ⟨?_, ?_⟩
      · rw [← e]; exact congrArg _ (funext fun i => ((hr i).2.2.2.1 ls hrest).1)
      · rw [← e]
        refine merge_WF hv _ _ (fun l hl => ?_) fun i => ((hr i).2.2.2.1 ls hrest).2
        rcases List.mem_append.mp hl with hl | hl
        · exact hlab l hl
        · exact hs.2.2 ls hrest l hl

theorem Nice.nil {f : I → Ty} (h : ∀ i, f i = .nil) : Nice L K f := .inr (.inr ⟨.row [], by simp [Kind.In], fun i => by rw [h i]; trivial⟩)

theorem nice_cut {s : Sig} (hs : s.All L) {own : I → Nat → Ty} (h : ∀ i j k, s.kinds[j]? = some k → (own i j).WF K k) (hc : ∀ i, s.Cut (own i)) (j : Nat) : Nice L K fun i => own i j := by
  cases hj : s.kinds[j]? with
  | none => exact .nil fun i => hc i j (List.getElem?_eq_none_iff.mp hj)
  | some k => exact .inr (.inr ⟨k, kinds_all hs j k hj, fun i => h i j k hj⟩)

/-- Matching, where nothing is given beyond the abstract types -/
theorem Match_cut (hΓ : EnvRel b₀ L K φ Γ Γ') (hv : Valid L φ K b₀) {s : Sig} (hs : s.All L) (hs' : s.WF) {a : I → Ty} {own : I → Nat → Ty}
    (hw : ∀ i, (a i).WF K .ty) (h : ∀ i, s.Match K (Γ i) (a i) (own i) ∧ s.Cut (own i)) :
    (∀ i j k, s.kinds[j]? = some k → (own i j).WF K k) ∧ (s.Match K Γ' (merge L φ a) (fun j => merge L φ fun i => own i j) ∧ s.Cut fun j => merge L φ fun i => own i j) := by
  obtain ⟨h₁, h₂⟩ := Match_merge hΓ hv hs hs' hw fun i => (h i).1
  refine ⟨h₁, h₂ (nice_cut hs h₁ fun i => (h i).2), fun j hj => ?_⟩
  show merge L φ (fun i => own i j) = .nil
  rw [show (fun i => own i j) = fun _ => .nil from funext fun i => (h i).2 j hj]; exact merge_atom φ trivial

/-! ## Expressions -/

/-- What the induction says about one expression. -/
def Merges (L : List String) (e : Exp) : Prop :=
  ∀ (I : Type) [Nonempty I] (K : List Kind) (φ : (I → Ty) → Ty) (Γ : I → Env) (Γ' : Env) (b₀ : Nat), Valid L φ K b₀ → EnvRel b₀ L K φ Γ Γ' →
    ∀ (ns : I → List Kind) (t : I → Ty), (∀ i, HasTy e K (Γ i) (ns i) (t i)) →
      ∃ n, (∀ i, ns i = n) ∧ (∀ i, (t i).WF (K ++ n) .ty) ∧
        ∀ φ', Valid L φ' (K ++ n) b₀ → Agree L K φ φ' → HasTy e K Γ' n (merge L φ' t)

theorem Merges.use {e : Exp} (he : Merges L e) (hv : Valid L φ K b₀) (hΓ : EnvRel b₀ L K φ Γ Γ') (ns : I → List Kind) (t : I → Ty)
    (h : ∀ i, HasTy e K (Γ i) (ns i) (t i)) : ∃ n, (∀ i, ns i = n) ∧ (∀ i, (t i).WF (K ++ n) .ty) ∧
        ∀ φ', Valid L φ' (K ++ n) b₀ → Agree L K φ φ' → HasTy e K Γ' n (merge L φ' t) := he I K φ Γ Γ' b₀ hv hΓ ns t h

/-- For an expression whose type does not mention the abstract types it makes -/
theorem Merges.pure {e : Exp} (he : Merges L e) (hv : Valid L φ K b₀) (hΓ : EnvRel b₀ L K φ Γ Γ') {ns : I → List Kind} {t : I → Ty}
    (h : ∀ i, HasTy e K (Γ i) (ns i) (t i)) (hw : ∀ i, (t i).WF K .ty) : ∃ n, HasTy e K Γ' n (merge L φ t) := by
  obtain ⟨n, _, _, h'⟩ := he.use hv hΓ ns t h
  obtain ⟨φ', hv', hag⟩ := hv.extend n
  exact ⟨n, by rw [← hag.ty hw]; exact h' φ' hv' hag⟩

theorem nil_case {e : Exp} (_ : Valid L φ K b₀) {ns : I → List Kind} {t : I → Ty} (hns : ∀ i, ns i = []) (hw : ∀ i, (t i).WF K .ty)
    (h : HasTy e K Γ' [] (merge L φ t)) :
    ∃ n, (∀ i, ns i = n) ∧ (∀ i, (t i).WF (K ++ n) .ty) ∧ ∀ φ', Valid L φ' (K ++ n) b₀ → Agree L K φ φ' → HasTy e K Γ' n (merge L φ' t) :=
  ⟨[], hns, fun i => (hw i).weaken [], fun φ' _ hag => by rw [hag.ty hw]; exact h⟩

theorem merges : ∀ (e : Exp), e.All L → Merges L e
  | .var x, _ => fun I _ K φ Γ Γ' b₀ hv hΓ ns t h => by
    cases hΓ x with
    | none h' => obtain ⟨_, _, _, h, _⟩ := h pick; rw [h' pick] at h; cases h
    | fct _ _ _ _ _ _ h' _ _ => obtain ⟨_, _, _, h, _⟩ := h pick; rw [h' pick] at h; cases h
    | val S S' _ _ h₁ h₂ r _ =>
      obtain ⟨hw, hs⟩ := r.here hv fun i => by obtain ⟨_, S₀, _, h, h'⟩ := h i; rw [h₁ i] at h; cases h; exact h'
      exact nil_case hv (fun i => (h i).1) hw ⟨rfl, S', _, h₂, hs⟩
  | .int, _ => fun I _ K φ Γ Γ' b₀ hv hΓ ns t h => by
    have e : t = fun _ => .int := funext fun i => (h i).2
    subst e; exact nil_case hv (fun i => (h i).1) (fun _ => trivial) ⟨rfl, merge_atom φ trivial⟩
  | .bool, _ => fun I _ K φ Γ Γ' b₀ hv hΓ ns t h => by
    have e : t = fun _ => .bool := funext fun i => (h i).2
    subst e; exact nil_case hv (fun i => (h i).1) (fun _ => trivial) ⟨rfl, merge_atom φ trivial⟩
  | .emp, _ => fun I _ K φ Γ Γ' b₀ hv hΓ ns t h => by
    have e : t = fun _ => .rcd .nil := funext fun i => (h i).2
    subst e; exact nil_case hv (fun i => (h i).1) (fun _ => trivial) ⟨rfl, by rw [merge_rcd, merge_atom φ (c := .nil) trivial]⟩
  | .lam e, hL => fun I _ K φ Γ Γ' b₀ hv hΓ ns t h => by
    have : ∀ i, ∃ p : Ty × Ty × List Kind, t i = .arr p.1 p.2.1 ∧ p.1.WF K .ty ∧ HasTy e K (.mono p.1 :: Γ i) p.2.2 p.2.1 ∧ p.2.1.WF K .ty := fun i => by
      obtain ⟨_, a, b, ms, h⟩ := h i; exact ⟨(a, b, ms), h⟩
    obtain ⟨p, hp⟩ := ch this
    have e : t = fun i => .arr (p i).1 (p i).2.1 := funext fun i => (hp i).1
    subst e
    have ha := fun i => (hp i).2.1
    have hb := fun i => (hp i).2.2.2
    obtain ⟨m, hm⟩ := (merges e hL).pure hv (hΓ.cons (mono_rel ha)) (fun i => (hp i).2.2.1) hb
    exact nil_case hv (fun i => (h i).1) (fun i => ⟨ha i, hb i⟩) ⟨rfl, _, _, m, merge_arr φ _ _, hv.ty ha, hm, hv.ty hb⟩
  | .app f e, hL => fun I _ K φ Γ Γ' b₀ hv hΓ ns t h => by
    have : ∀ i, ∃ p : Ty × List Kind × List Kind, HasTy f K (Γ i) p.2.1 (.arr p.1 (t i)) ∧ (Ty.arr p.1 (t i)).WF K .ty ∧ HasTy e K (Γ i) p.2.2 p.1 := fun i => by
      obtain ⟨_, a, ms, ms', h⟩ := h i; exact ⟨(a, ms, ms'), h⟩
    obtain ⟨p, hp⟩ := ch this
    obtain ⟨m, hm⟩ := (merges f hL.1).pure hv hΓ (fun i => (hp i).1) fun i => (hp i).2.1
    obtain ⟨m', hm'⟩ := (merges e hL.2).pure hv hΓ (fun i => (hp i).2.2) fun i => (hp i).2.1.1
    rw [merge_arr] at hm
    exact nil_case hv (fun i => (h i).1) (fun i => (hp i).2.1.2) ⟨rfl, _, m, m', hm, ⟨hv.ty fun i => (hp i).2.1.1, hv.ty fun i => (hp i).2.1.2⟩, hm'⟩
  | .ext e l e', hL => fun I _ K φ Γ Γ' b₀ hv hΓ ns t h => by
    have : ∀ i, ∃ p : Ty × Ty × List Kind × List Kind, t i = .rcd (p.1.insert l p.2.1) ∧ HasTy e K (Γ i) p.2.2.1 (.rcd p.1) ∧ p.1.WF K (.row [l]) ∧
        HasTy e' K (Γ i) p.2.2.2 p.2.1 ∧ p.2.1.WF K .ty := fun i => by
      obtain ⟨_, r, a, ms, ms', h⟩ := h i; exact ⟨(r, a, ms, ms'), h⟩
    obtain ⟨p, hp⟩ := ch this
    have et : t = fun i => .rcd ((p i).1.insert l (p i).2.1) := funext fun i => (hp i).1
    subst et
    have hr := fun i => (hp i).2.2.1
    have ha := fun i => (hp i).2.2.2.2
    have hl : (Kind.row [l]).In L := fun l' h => by simp at h; exact h ▸ hL.1
    obtain ⟨m, hm⟩ := (merges e hL.2.1).pure hv hΓ (fun i => (hp i).2.1) fun i => (hr i).mono_row (by simp)
    obtain ⟨m', hm'⟩ := (merges e' hL.2.2).pure hv hΓ (fun i => (hp i).2.2.2.1) ha
    rw [merge_rcd] at hm
    exact nil_case hv (fun i => (h i).1) (fun i => WF_insert (ls := []) (by simp) (ha i) (hr i))
      ⟨rfl, _, _, m, m', by rw [merge_rcd, merge_insert φ hL.1 fun i => look_of_WF (hr i) List.mem_cons_self], hm, merge_WF hv _ _ hl hr, hm', hv.ty ha⟩
  | .drop e l, hL => fun I _ K φ Γ Γ' b₀ hv hΓ ns t h => by
    have : ∀ i, ∃ p : Ty × Ty × List Kind, t i = .rcd p.1 ∧ HasTy e K (Γ i) p.2.2 (.rcd (p.1.insert l p.2.1)) ∧ p.1.WF K (.row [l]) ∧ p.2.1.WF K .ty := fun i => by
      obtain ⟨_, r, a, ms, h⟩ := h i; exact ⟨(r, a, ms), h⟩
    obtain ⟨p, hp⟩ := ch this
    have et : t = fun i => .rcd (p i).1 := funext fun i => (hp i).1
    subst et
    have hr := fun i => (hp i).2.2.1
    have ha := fun i => (hp i).2.2.2
    have hl : (Kind.row [l]).In L := fun l' h => by simp at h; exact h ▸ hL.1
    obtain ⟨m, hm⟩ := (merges e hL.2).pure hv hΓ (fun i => (hp i).2.1) fun i => WF_insert (ls := []) (by simp) (ha i) (hr i)
    rw [merge_rcd, merge_insert φ hL.1 fun i => look_of_WF (hr i) List.mem_cons_self] at hm
    exact nil_case hv (fun i => (h i).1) (fun i => (hr i).mono_row (by simp)) ⟨rfl, _, _, m, merge_rcd φ _, hm, merge_WF hv _ _ hl hr, hv.ty ha⟩
  | .dot e l, hL => fun I _ K φ Γ Γ' b₀ hv hΓ ns t h => by
    have : ∀ i, ∃ p : Ty × List Kind, HasTy e K (Γ i) p.2 (.rcd p.1) ∧ p.1.WF K (.row []) ∧ p.1.look l = some (t i) := fun i => by
      obtain ⟨_, r, ms, h⟩ := h i; exact ⟨(r, ms), h⟩
    obtain ⟨p, hp⟩ := ch this
    obtain ⟨m, hm⟩ := (merges e hL.2).pure hv hΓ (fun i => (hp i).1) fun i => (hp i).2.1
    rw [merge_rcd] at hm
    exact nil_case hv (fun i => (h i).1) (fun i => (WF_look (hp i).2.1 (hp i).2.2).2.1)
      ⟨rfl, _, m, hm, merge_WF hv _ _ (by simp [Kind.In]) fun i => (hp i).2.1, merge_look_eq hv hL.1 (by simp) (fun i => (hp i).2.1) fun i => (hp i).2.2⟩
  | .typ w, hL => fun I _ K φ Γ Γ' b₀ hv hΓ ns t h => by
    obtain ⟨a, ha⟩ := ch fun i => (h i).2
    have et : t = fun i => .typ (a i) := funext fun i => (ha i).1
    subst et
    have hw := fun i => (ha i).2.2
    have := (Is_here hΓ hv (own := fun _ _ => .nil) (fun _ => .nil fun _ => rfl) w hL (k := .ty) trivial hw fun i => (ha i).2.1).2
    rw [show (fun _ : Nat => merge L φ fun _ : I => Ty.nil) = fun _ => .nil from funext fun _ => merge_atom φ trivial] at this
    exact nil_case hv (fun i => (h i).1) hw ⟨rfl, _, merge_typ φ a, this, hv.ty hw⟩
  | .seal e s, hL => fun I _ K φ Γ Γ' b₀ hv hΓ ns t h => by
    have : ∀ i, ∃ p : Ty × (Nat → Ty) × List Kind, HasTy e K (Γ i) p.2.2 p.1 ∧ p.1.WF K .ty ∧ (s.Match K (Γ i) p.1 p.2.1 ∧ s.Cut p.2.1) := fun i => by
      obtain ⟨_, _, a, own, ms, h₁, h₂, h₃, _⟩ := h i; exact ⟨(a, own, ms), h₁, h₂, h₃⟩
    obtain ⟨p, hp⟩ := ch this
    have hs := (h pick).2.1
    have hw : ∀ i, (t i).WF (K ++ s.kinds) .ty := fun i => by obtain ⟨h₁, _, _, _, _, _, _, _, _, h₂⟩ := h i; rw [← h₁]; exact h₂
    refine ⟨s.kinds, fun i => (h i).1, hw, fun φ' hv' hag => ?_⟩
    obtain ⟨m, hm⟩ := (merges e hL.1).pure hv hΓ (fun i => (hp i).1) fun i => (hp i).2.1
    exact ⟨rfl, hs, _, _, m, hm, hv.ty fun i => (hp i).2.1, (Match_cut hΓ hv hL.2 hs (fun i => (hp i).2.1) fun i => (hp i).2.2).2,
      Self_merge hΓ hv hv' hag hL.2 hw fun i => by obtain ⟨hn, _, _, _, _, _, _, _, h, _⟩ := h i; rw [hn] at h; exact h, hv'.ty hw⟩
  | .let_ e e', hL => fun I _ K φ Γ Γ' b₀ hv hΓ ns t h => by
    by_cases hval : e.isValue
    · simp only [HasTy, hval, ite_true] at h ⊢
      obtain ⟨a, ha⟩ := ch fun i => (h i).1
      have hrel : EntryRel b₀ L K φ (fun i => some (.val (fun K' a => HasTy e K' (Γ i) [] a) fun _ _ => False)) (some (.val (fun K' a => HasTy e K' Γ' [] a) fun _ _ => False)) := by
        refine .val _ _ _ _ (fun _ => rfl) rfl (fun ms φ' hv' hag t ht => ?_) fun _ _ h => (h pick).elim
        obtain ⟨n, hn, hw, h'⟩ := (merges e hL.1).use hv' (hΓ.later hag) (fun _ => []) t ht
        obtain rfl := hn pick
        simp only [List.append_nil] at hw h'
        exact ⟨hw, h' φ' hv' (Agree.refl _ _)⟩
      obtain ⟨n, hn, hw, h'⟩ := (merges e' hL.2).use hv (hΓ.cons hrel) ns t fun i => (h i).2
      refine ⟨n, hn, hw, fun φ' hv' hag => ⟨?_, h' φ' hv' hag⟩⟩
      obtain ⟨n₀, hn₀, _, h₀⟩ := (merges e hL.1).use hv hΓ (fun _ => []) a ha
      obtain rfl := hn₀ pick
      exact ⟨_, h₀ φ (by simpa using hv) (Agree.refl _ _)⟩
    · simp only [HasTy, hval] at h ⊢
      have : ∀ i, ∃ p : List Kind × Ty × List Kind, ns i = p.1 ++ p.2.2 ∧ HasTy e K (Γ i) p.1 p.2.1 ∧
          HasTy e' (K ++ p.1) (.mono p.2.1 :: Γ i) p.2.2 (t i) := fun i => by
        have := h i; simp only [Bool.false_eq_true, ite_false] at this
        obtain ⟨ms, a, ns', h⟩ := this; exact ⟨(ms, a, ns'), h⟩
      obtain ⟨p, hp⟩ := ch this
      obtain ⟨m, hm, hwa, h₁⟩ := (merges e hL.1).use hv hΓ (fun i => (p i).1) (fun i => (p i).2.1) fun i => (hp i).2.1
      have h₂ : ∀ i, HasTy e' (K ++ m) (.mono (p i).2.1 :: Γ i) (p i).2.2 (t i) := fun i => by have := (hp i).2.2; rwa [hm i] at this
      obtain ⟨φ₁, hv₁, hag₁⟩ := hv.extend m
      obtain ⟨n, hn, hw, _⟩ := (merges e' hL.2).use hv₁ ((hΓ.later hag₁).cons (mono_rel hwa)) _ t h₂
      refine ⟨m ++ n, fun i => by rw [(hp i).1, hm i, hn i], fun i => by rw [← List.append_assoc]; exact hw i, fun φ' hv' hag => ?_⟩
      rw [← List.append_assoc] at hv'
      obtain ⟨n', hn', _, h₃⟩ := (merges e' hL.2).use (hv'.prefix (by simp; have := hv.base; omega)) ((hΓ.later hag).cons (mono_rel hwa)) _ t h₂
      have : n' = n := (hn' pick).symm.trans (hn pick)
      subst this
      simp only [Bool.false_eq_true, ite_false]
      exact ⟨m, _, n', rfl, h₁ φ' (hv'.prefix (by simp; have := hv.base; omega)) hag, h₃ φ' hv' (Agree.refl _ _)⟩
  | .letF s e e', hL => fun I _ K φ Γ Γ' b₀ hv hΓ ns t h => by
    have hs := (h pick).1
    have hbody : ∀ {ms : List Kind} {φ' : (I → Ty) → Ty}, Valid L φ' (K ++ ms) b₀ → Agree L K φ φ' → ∀ (ns : I → List Kind) (b : I → Ty),
        (∀ i, ∃ p, s.Self (K ++ ms) (Γ i) (fun j => .con ((K ++ ms).length + j)) p (K ++ ms ++ s.kinds) ∧ p.WF (K ++ ms ++ s.kinds) .ty ∧
          HasTy e (K ++ ms ++ s.kinds) (.mono p :: Γ i) (ns i) (b i)) →
        ∃ n, (∀ i, ns i = n) ∧ (∀ i, (b i).WF (K ++ ms ++ s.kinds ++ n) .ty) ∧
          ∀ φ'', Valid L φ'' (K ++ ms ++ s.kinds ++ n) b₀ → Agree L (K ++ ms) φ' φ'' →
            ∃ p, s.Self (K ++ ms) Γ' (fun j => .con ((K ++ ms).length + j)) p (K ++ ms ++ s.kinds) ∧ p.WF (K ++ ms ++ s.kinds) .ty ∧
              HasTy e (K ++ ms ++ s.kinds) (.mono p :: Γ') n (merge L φ'' b) := by
      intro ms φ' hv' hag ns b hb
      obtain ⟨p, hp⟩ := ch hb
      have hw := fun i => (hp i).2.1
      have hΓ₁ := hΓ.later (ms := ms) hag
      obtain ⟨φ₁, hv₁, hag₁⟩ := hv'.extend s.kinds
      obtain ⟨n, hn, hwb, _⟩ := (merges e hL.2.1).use hv₁ ((hΓ₁.later hag₁).cons (mono_rel hw)) ns b fun i => (hp i).2.2
      refine ⟨n, hn, hwb, fun φ'' hv'' hag'' => ?_⟩
      obtain ⟨n', hn', _, h₃⟩ := (merges e hL.2.1).use (hv''.prefix (by simp; have := hv'.base; simp at this; omega)) ((hΓ₁.later hag'').cons (mono_rel hw)) ns b fun i => (hp i).2.2
      have : n' = n := (hn' pick).symm.trans (hn pick)
      subst this
      exact ⟨merge L φ'' p, Self_merge hΓ₁ hv' (hv''.prefix (by simp; have := hv'.base; simp at this; omega)) hag'' hL.1 hw fun i => (hp i).1, (hv''.prefix (by simp; have := hv'.base; simp at this; omega)).ty hw, h₃ φ'' hv'' (Agree.refl _ _)⟩
    have hrel : EntryRel b₀ L K φ (fun i => some (.fct (fun K' a own => s.Match K' (Γ i) a own ∧ s.Cut own) (fun K' ms b => ∃ p, s.Self K' (Γ i) (fun j => .con (K'.length + j)) p (K' ++ s.kinds) ∧
          p.WF (K' ++ s.kinds) .ty ∧ HasTy e (K' ++ s.kinds) (.mono p :: Γ i) ms b) s.kinds.length))
        (some (.fct (fun K' a own => s.Match K' Γ' a own ∧ s.Cut own) (fun K' ms b => ∃ p, s.Self K' Γ' (fun j => .con (K'.length + j)) p (K' ++ s.kinds) ∧
          p.WF (K' ++ s.kinds) .ty ∧ HasTy e (K' ++ s.kinds) (.mono p :: Γ') ms b) s.kinds.length)) :=
      .fct _ _ _ _ _ s.kinds (fun _ => rfl) rfl ⟨rfl, kinds_all hL.1, fun ms φ' hv' hag a own hw ha => Match_cut (hΓ.later hag) hv' hL.1 hs hw ha,
        fun ms φ' hv' hag ns b hb => hbody hv' hag ns b hb⟩
    obtain ⟨n, hn, hw, h'⟩ := (merges e' hL.2.2).use hv (hΓ.cons hrel) ns t fun i => (h i).2.2
    refine ⟨n, hn, hw, fun φ' hv' hag => ⟨hs, ?_, h' φ' hv' hag⟩⟩
    have : ∀ i, ∃ q : List Kind × Ty, ∃ p, s.Self K (Γ i) (fun j => .con (K.length + j)) p (K ++ s.kinds) ∧ p.WF (K ++ s.kinds) .ty ∧
        HasTy e (K ++ s.kinds) (.mono p :: Γ i) q.1 q.2 := fun i => by obtain ⟨_, ⟨ms, b, h⟩, _⟩ := h i; exact ⟨(ms, b), h⟩
    obtain ⟨q, hq⟩ := ch this
    have hb := hbody (ms := []) (φ' := φ) (by simpa using hv) (Agree.refl _ _) (fun i => (q i).1) (fun i => (q i).2) (by rw [List.append_nil]; exact hq)
    rw [List.append_nil] at hb
    obtain ⟨m, _, _, hb⟩ := hb
    obtain ⟨φ₁, hv₁, hag₁⟩ := hv.extend (s.kinds ++ m)
    rw [← List.append_assoc] at hv₁
    exact ⟨m, _, hb φ₁ hv₁ hag₁⟩
  | .appF f e, hL => fun I _ K φ Γ Γ' b₀ hv hΓ ns t h => by
    cases hΓ f with
    | none h' => obtain ⟨_, _, _, h, _⟩ := h pick; rw [h' pick] at h; cases h
    | val _ _ _ _ h' _ _ _ => obtain ⟨_, _, _, h, _⟩ := h pick; rw [h' pick] at h; cases h
    | fct arg body m arg' body' ps h₁ h₂ r =>
      have : ∀ i, ∃ p : Ty × (Nat → Ty) × List Kind × Ty, HasTy e K (Γ i) p.2.2.1 p.1 ∧ p.1.WF K .ty ∧ arg i K p.1 p.2.1 ∧
          body i K (ns i) p.2.2.2 ∧ t i = p.2.2.2.subst (fill K.length m p.2.1) := fun i => by
        obtain ⟨_, _, _, h, a, own, ms, b, h'⟩ := h i
        rw [h₁ i] at h; cases h; exact ⟨(a, own, ms, b), h'⟩
      obtain ⟨p, hp⟩ := ch this
      have hwa := fun i => (hp i).2.1
      obtain ⟨m₀, hm₀⟩ := (merges e hL).pure hv hΓ (fun i => (hp i).1) hwa
      have hr := r.arg [] φ (by simpa using hv) (Agree.refl _ _) (fun i => (p i).1) (fun i => (p i).2.1)
      have hrb := r.body [] φ (by simpa using hv) (Agree.refl _ _) ns fun i => (p i).2.2.2
      simp only [List.append_nil] at hr hrb
      obtain ⟨ho, ha'⟩ := hr hwa fun i => (hp i).2.2.1
      obtain ⟨n, hn, hwb, hb'⟩ := hrb fun i => (hp i).2.2.2.1
      have hm := r.arity
      have et : t = fun i => (p i).2.2.2.subst (fill K.length ps.length (p i).2.1) := funext fun i => by rw [← hm]; exact (hp i).2.2.2.2
      subst et
      refine ⟨n, hn, fun i => subst_WF (fill_WF (ho i)) (hwb i), fun φ' hv' hag => ?_⟩
      refine ⟨arg', body', m, h₂, _, _, m₀, _, hm₀, hv.ty hwa, ha', hb' _ (pull_valid hv.base hv' ho) (hag.trans (ms := []) ?_), ?_⟩
      · simpa using pull_agree hv.base hv' ho
      · rw [hm]
        refine merge_subst hv.base hv' ho (fun j _ hj => (r.labels j _ hj).elim) (fun j hj => ?_) _ .ty trivial hwb
        have hj' := List.getElem?_eq_getElem hj
        exact (hag _ _ (r.labels j _ hj') fun i => ho i j _ hj').symm

/-! ## The scheme -/

/-- Every label of an expression. -/
def WTy.collect : WTy → List String
  | path _ ls | same _ ls => ls
  | arr a b => a.collect ++ b.collect
  | typ a => a.collect
  | rcd r => r.collect
  | cons l a r => l :: (a.collect ++ r.collect)
  | ownA _ a | pathA _ _ a => a.collect
  | _ => []

def Sig.collect (s : Sig) : List String := s.types ++ s.fields.collect ++ s.rest.getD []

def Exp.collect : Exp → List String
  | .lam e => e.collect
  | .app f e => f.collect ++ e.collect
  | .ext e l e' => l :: (e.collect ++ e'.collect)
  | .drop e l | .dot e l => l :: e.collect
  | .typ w => w.collect
  | .seal e s => e.collect ++ s.collect
  | .let_ e e' => e.collect ++ e'.collect
  | .letF s e e' => s.collect ++ (e.collect ++ e'.collect)
  | .appF _ e => e.collect
  | _ => []

theorem WTy.all_of : ∀ {w : WTy}, (∀ l ∈ w.collect, l ∈ L) → w.All L
  | .path _ _, h | .same _ _, h => h
  | .arr _ _, h => ⟨all_of fun l hl => h l (List.mem_append_left _ hl), all_of fun l hl => h l (List.mem_append_right _ hl)⟩
  | .typ a, h => all_of (w := a) h
  | .rcd r, h => all_of (w := r) h
  | .cons l a r, h => ⟨h l List.mem_cons_self, all_of fun l' hl => h l' (List.mem_cons_of_mem _ (List.mem_append_left _ hl)),
      all_of fun l' hl => h l' (List.mem_cons_of_mem _ (List.mem_append_right _ hl))⟩
  | .ownA _ a, h | .pathA _ _ a, h => all_of (w := a) h
  | .int, _ | .bool, _ | .own _, _ | .nil, _ | .bv _ _, _ => trivial

theorem Sig.all_of {s : Sig} (h : ∀ l ∈ s.collect, l ∈ L) : s.All L :=
  ⟨fun l hl => h l (List.mem_append_left _ (List.mem_append_left _ hl)), WTy.all_of fun l hl => h l (List.mem_append_left _ (List.mem_append_right _ hl)),
    fun ls hls l hl => h l (List.mem_append_right _ (by rw [hls]; exact hl))⟩

theorem Exp.all_of : ∀ {e : Exp}, (∀ l ∈ e.collect, l ∈ L) → e.All L
  | .lam e, h => all_of (e := e) h
  | .app _ _, h => ⟨all_of fun l hl => h l (List.mem_append_left _ hl), all_of fun l hl => h l (List.mem_append_right _ hl)⟩
  | .ext _ l _, h => ⟨h l List.mem_cons_self, all_of fun l' hl => h l' (List.mem_cons_of_mem _ (List.mem_append_left _ hl)),
      all_of fun l' hl => h l' (List.mem_cons_of_mem _ (List.mem_append_right _ hl))⟩
  | .drop _ l, h | .dot _ l, h => ⟨h l List.mem_cons_self, all_of fun l' hl => h l' (List.mem_cons_of_mem _ hl)⟩
  | .typ _, h => WTy.all_of h
  | .seal _ _, h => ⟨all_of fun l hl => h l (List.mem_append_left _ hl), Sig.all_of fun l hl => h l (List.mem_append_right _ hl)⟩
  | .let_ _ _, h => ⟨all_of fun l hl => h l (List.mem_append_left _ hl), all_of fun l hl => h l (List.mem_append_right _ hl)⟩
  | .letF _ _ _, h => ⟨Sig.all_of fun l hl => h l (List.mem_append_left _ hl),
      all_of fun l hl => h l (List.mem_append_right _ (List.mem_append_left _ hl)),
      all_of fun l hl => h l (List.mem_append_right _ (List.mem_append_right _ hl))⟩
  | .appF _ e, h => all_of (e := e) h
  | .var _, _ | .int, _ | .bool, _ | .emp, _ => trivial

theorem look_unk {u : (I → Ty) → Ty} (hu : ∀ g, ∃ j, u g = .unk j) (l : String) (f : I → Ty) : (∀ i, (f i).look l = none) → (merge L u f).look l = none := by
  induction f using family_induct (L := L) with
  | x_1 => infer_instance
  | atom c hc => intro h; rw [merge_atom _ hc]; exact h pick
  | arr a b => intro _; rw [merge_arr]; rfl
  | typ a => intro _; rw [merge_typ]; rfl
  | rcd a => intro _; rw [merge_rcd]; rfl
  | row l' hl f hf iha ihr =>
    intro h; rw [merge_look _ hl hf]
    have hne : l ≠ l' := fun e => by have := hf pick; rw [← e, h pick] at this; cases this
    rw [look_insert_ne hne]; exact ihr fun i => by rw [look_without]; split <;> simp [h i]
  | app c a => intro _; rw [merge_app]; rfl
  | lam _ a => intro _; rw [merge_lam]; rfl
  | differ f hd => intro _; rw [merge_differ _ hd]; obtain ⟨j, h⟩ := hu f; rw [h]; rfl

/-- An overlay asks finitely many questions, all well-formed. -/
theorem finite_questions_uni {K : List Kind} {o : Option Nat} {f : I → Ty} {k : Kind} (h : Uni L K o f k) : ∃ F : List (I → Ty),
    (∀ g ∈ F, ∃ k : Kind, k.In L ∧ ∀ i, (g i).WF K k) ∧
    (∀ (u : (I → Ty) → Ty) (s : Nat → Ty) (φ : (I → Ty) → Ty), (∀ g, ∃ j, u g = .unk j) → (∀ g ∈ F, (u g).fillIn s = φ g) →
      (merge L u f).fillIn s = merge L φ f) := by
  induction h with
  | atom c _ hc =>
    refine ⟨[], by simp, fun u s φ _ _ => ?_⟩
    rw [merge_atom _ hc, merge_atom _ hc]
    cases c <;> first | rfl | exact hc.elim
  | arr a b _ _ iha ihb =>
    obtain ⟨F, hF, h₁⟩ := iha
    obtain ⟨G, hG, h₂⟩ := ihb
    refine ⟨F ++ G, fun g hg => (List.mem_append.mp hg).elim (hF g) (hG g), fun u s φ hu hs => ?_⟩
    rw [merge_arr, merge_arr, fillIn, h₁ u s φ hu fun g hg => hs g (List.mem_append_left _ hg), h₂ u s φ hu fun g hg => hs g (List.mem_append_right _ hg)]
  | typ a _ ih => obtain ⟨F, hF, h₁⟩ := ih; exact ⟨F, hF, fun u s φ hu hs => by rw [merge_typ, merge_typ, fillIn, h₁ u s φ hu hs]⟩
  | rcd a _ ih => obtain ⟨F, hF, h₁⟩ := ih; exact ⟨F, hF, fun u s φ hu hs => by rw [merge_rcd, merge_rcd, fillIn, h₁ u s φ hu hs]⟩
  | app c a _ _ ih => obtain ⟨F, hF, h₁⟩ := ih; exact ⟨F, hF, fun u s φ hu hs => by rw [merge_app, merge_app, fillIn, h₁ u s φ hu hs]⟩
  | row l r a ls hl _ hr _ ihr iha =>
    obtain ⟨F, hF, h₁⟩ := iha
    obtain ⟨G, hG, h₂⟩ := ihr
    refine ⟨F ++ G, fun g hg => (List.mem_append.mp hg).elim (hF g) (hG g), fun u s φ hu hs => ?_⟩
    have hr' := fun i => look_of_WF (hr.wf i) List.mem_cons_self
    rw [merge_insert _ hl hr', merge_insert _ hl hr', insert_fillIn s (look_unk hu l _ hr'), h₁ u s φ hu fun g hg => hs g (List.mem_append_left _ hg),
      h₂ u s φ hu fun g hg => hs g (List.mem_append_right _ hg)]
  | differ f k hd hk h =>
    exact ⟨[f], fun g hg => by rw [List.mem_singleton.mp hg]; exact ⟨k, hk, h⟩, fun u s φ _ hs => by
      rw [merge_differ _ hd, merge_differ _ hd]; exact hs f (List.mem_singleton.mpr rfl)⟩

theorem finite_questions {K : List Kind} (f : I → Ty) (k : Kind) (hk : k.In L) (h : ∀ i, (f i).WF K k) : ∃ F : List (I → Ty),
    (∀ g ∈ F, ∃ k : Kind, k.In L ∧ ∀ i, (g i).WF K k) ∧
    (∀ (u : (I → Ty) → Ty) (s : Nat → Ty) (φ : (I → Ty) → Ty), (∀ g, ∃ j, u g = .unk j) → (∀ g ∈ F, (u g).fillIn s = φ g) →
      (merge L u f).fillIn s = merge L φ f) := finite_questions_uni (Uni.closed (p := none) f k hk h)

theorem least {P : Nat → Prop} : ∀ n, P n → ∃ m, P m ∧ ∀ n, P n → m ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    by_cases h' : ∃ m, m < n ∧ P m
    · obtain ⟨m, hm, hp⟩ := h'; exact ih m hm hp
    · exact ⟨n, h, fun m hm => Nat.le_of_not_lt fun hlt => h' ⟨m, hlt, hm⟩⟩

theorem WF_row_all {K : List Kind} : ∀ {r : Ty} {ls₀ : List String} (ls : List String), r.WF K (.row ls₀) → (∀ l ∈ ls, r.WF K (.row [l])) → r.WF K (.row ls)
  | .nil, _, _, _, _ => trivial
  | .con i, _, ls, ⟨ls', h, _⟩, h' => ⟨ls', h, fun l hl => by
      obtain ⟨ls'', h₁, h₂⟩ := h' l hl
      rw [h] at h₁; cases h₁; exact h₂ l List.mem_cons_self⟩
  | .cons m a r, _, ls, ⟨_, h₂, h₃, h₄⟩, h' => by
    refine ⟨fun hm => (h' m hm).1 List.mem_cons_self, h₂, WF_row_all (m :: ls) h₃ fun l hl => ?_, h₄⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact h₃.mono_row (by simp)
    · exact (h' l hl).2.2.1.mono_row (by simp)

theorem not_con {K : List Kind} {m : Nat} {o : Option Nat} : ∀ {t : Ty} {k : Kind}, t.WF K (.con m) → t.WF K k o → k = .con m
  | .con _, .ty, h, h' => by have h : K[_]? = _ := h; rw [show K[_]? = _ from h'] at h; cases h
  | .con _, .row _, h, ⟨_, h', _⟩ => by have h : K[_]? = _ := h; rw [h'] at h; cases h
  | .con _, .con _, h, h' => by have h : K[_]? = _ := h; rw [show K[_]? = _ from h'] at h; cases h; rfl
  | .lam _ _, .con _, h, h' => by rw [← h.1, h'.1]
  | .lam _ _, .ty, _, h | .lam _ _, .row _, _, h => h.elim
  | .int, _, h, _ | .bool, _, h, _ | .nil, _, h, _ | .arr _ _, _, h, _ | .typ _, _, h, _ | .rcd _, _, h, _ | .cons _ _ _, _, h, _ | .app _ _, _, h, _ | .unk _, _, h, _ | .bv _ _, _, h, _ => h.elim

open Classical in
/-- What the members of a family have in common, as a scope and a kind. -/
theorem common {K : List Kind} (g : I → Ty) (hg : ∃ k : Kind, k.In L ∧ ∀ i, (g i).WF K k) : ∃ p : Nat × Kind, (∀ i, (g i).WF K p.2 ∧ (g i).Below p.1) ∧
    (∀ n, (∀ i, (g i).Below n) → p.1 ≤ n) ∧ ∀ (k : Kind), k.In L → (∀ i, (g i).WF K k) → ∀ (K' : List Kind) (t : Ty), t.WF K' p.2 → t.WF K' k := by
  obtain ⟨k, hkL, hk⟩ := hg
  obtain ⟨n, hn, hmin⟩ := least (P := fun n => ∀ i, (g i).Below n) K.length fun i => below_of_WF (hk i)
  cases k with
  | con => exact hkL.elim
  | ty =>
    refine ⟨(n, .ty), fun i => ⟨hk i, hn i⟩, hmin, fun k hL h K' t ht => ?_⟩
    cases k with
    | con => exact hL.elim
    | ty => exact ht
    | row ls => exact (not_both (hk pick) (h pick)).elim
  | row ls₀ =>
    refine ⟨(n, .row (L.filter fun l => decide (∀ i, (g i).WF K (.row [l])))), fun i => ⟨WF_row_all _ (hk i) fun l hl => ?_, hn i⟩, hmin, fun k hL h K' t ht => ?_⟩
    · simp only [List.mem_filter, decide_eq_true_eq] at hl; exact hl.2 i
    · cases k with
      | con => exact hL.elim
      | ty => exact (not_both (h pick) (hk pick)).elim
      | row ls =>
        refine ht.mono_row fun l hl => List.mem_filter.mpr ⟨hL l hl, decide_eq_true fun i => (h i).mono_row fun l' hl' => ?_⟩
        rw [List.mem_singleton.mp hl']; exact hl

end

open Classical in
/-- **Principal types.** The types of a program are exactly the instances of one scheme. -/
theorem principalTypes : PrincipalTypes := by
  rintro e ⟨ns₀, t₀, h₀⟩
  let I := { p : List Kind × Ty // HasTy e [] [] p.1 p.2 }
  haveI : Nonempty I := ⟨⟨(ns₀, t₀), h₀⟩⟩
  let L := e.collect
  have hL : e.All L := Exp.all_of fun _ h => h
  have hv₀ : Valid L (fun f : I → Ty => f pick) [] := ⟨by simp, fun f k _ h => h pick, fun f n _ h => h pick⟩
  have hΓ : ∀ φ : (I → Ty) → Ty, EnvRel 0 L [] φ (fun _ => []) [] := fun φ x => .none fun _ => by simp
  have H := fun (φ : (I → Ty) → Ty) (hv : Valid L φ []) =>
    (merges e hL).use hv (hΓ φ) (fun i => i.1.1) (fun i => i.1.2) fun i => i.2
  obtain ⟨n, hn, hw, _⟩ := H _ hv₀
  simp only [List.nil_append] at hw
  obtain ⟨F, hF, hfill⟩ := finite_questions (L := L) (fun i : I => i.1.2) .ty (by simp [Kind.In]) hw
  -- the scope and kind of each question
  have hc : ∀ g : I → Ty, ∃ p : Nat × Kind, g ∈ F → (∀ i, (g i).WF n p.2 ∧ (g i).Below p.1) ∧
      (∀ m, (∀ i, (g i).Below m) → p.1 ≤ m) ∧ ∀ (k : Kind), k.In L → (∀ i, (g i).WF n k) → ∀ (K' : List Kind) (t : Ty), t.WF K' p.2 → t.WF K' k := fun g => by
    by_cases hg : g ∈ F
    · obtain ⟨p, hp⟩ := common (L := L) g (hF g hg); exact ⟨p, fun _ => hp⟩
    · exact ⟨(0, .ty), fun h => absurd h hg⟩
  let q : (I → Ty) → Nat × Kind := fun g => (hc g).choose
  have hq := fun g => (hc g).choose_spec
  -- the number of each question
  have hj : ∀ g : I → Ty, ∃ j, g ∈ F → F[j]? = some g := fun g => by
    by_cases hg : g ∈ F
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hg; exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => absurd h hg⟩
  let u : (I → Ty) → Ty := fun g => .unk (hj g).choose
  have hu : ∀ g, ∃ j, u g = .unk j := fun g => ⟨_, rfl⟩
  refine ⟨⟨n, F.map q, merge L u fun i => i.1.2⟩, fun ns t => ⟨fun h => ?_, ?_⟩⟩
  · -- a typing is an instance: answer each question with this member
    let i : I := ⟨(ns, t), h⟩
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
    · rw [hfill u _ (fun f => f i) hu fun g hg => ?_]
      · exact (merge_proj (L := L) i (fun i : I => i.1.2) .ty none hw).symm
      · show (match F[(hj g).choose]? with | some g => g i | none => .nil) = g i
        rw [(hj g).choose_spec hg]
  · -- an instance is a typing: answer as the instance does
    rintro ⟨hns, s, hs, rfl⟩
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
    show HasTy e [] [] n' ((merge L u fun i : I => i.1.2).fillIn s)
    rw [hfill u s φ hu fun g hg => ?_]
    · exact h' φ hφ' (Agree.refl _ _)
    · show s _ = ite _ _ _
      rw [ite_eq_left hg]

/-! ## The rules reject programs -/

/-- `1 1` -/
example : ¬ ∃ ns t, HasTy (.app .int .int) [] [] ns t := by
  rintro ⟨ns, t, -, a, ms, ms', ⟨-, h⟩, -⟩; cases h

/-- `fun x => x` at `int -> bool` -/
example : ¬ HasTy (.lam (.var 0)) [] [] [] (.arr .int .bool) := by
  rintro ⟨-, a, b, ms, h, -, ⟨-, S, _, hS, hb⟩, -⟩
  simp only [List.getElem?_cons_zero, Option.some.injEq, Entry.mono, Entry.val.injEq] at hS
  obtain ⟨hS, -⟩ := hS; subst hS; subst hb; cases h

/-- `{include {a = 1}; a = 1}`: adding is not replacing (rule B) -/
example : ¬ ∃ ns t, HasTy (.ext (.ext .emp "a" .int) "a" .int) [] [] ns t := by
  rintro ⟨ns, t, -, r, a, ms, ms', -, ⟨-, r', a', _, _, h, -⟩, hw, -⟩
  cases h
  exact (WF_of_insert hw).1 List.mem_cons_self

/-- `x = {t = int; v = 1} :> {type t; v : t}; x.v` does not have type `int`: a hidden type stays hidden. -/
example : ¬ ∃ ns, HasTy (.let_ (.seal (.ext (.ext .emp "t" (.typ .int)) "v" .int) sigT) (.dot (.var 0) "v")) [] [] ns .int := by
  rintro ⟨ns, ms, a, ns', -, ⟨-, -, _, _, _, -, -, -, ⟨r, ⟨t₁, t₂, rfl, rfl, rfl⟩, rfl⟩, -⟩, -, r', _, ⟨-, S, _, hS, hv⟩, -, hl⟩
  simp only [List.getElem?_cons_zero, Option.some.injEq, Entry.mono, Entry.val.injEq] at hS
  obtain ⟨hS, -⟩ := hS; subst hS; cases hv
  simp [Sig.typeFields, sigT, Ty.insert, look] at hl

end OneML.Principal
