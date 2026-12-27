import OneML.FunctorsSafe

/-!
# Filling in abstract types keeps typings (for `OneML/FunctorsSig.lean`)

`typing_subst`: if constants `K` are replaced by types over `K₂` of the right kinds, a typing stays a typing.
-/

namespace OneML.Principal

open Ty

/-- Constants `K` are replaced by `s`, later ones are renumbered. -/
def up (k k₂ : Nat) (s : Nat → Ty) (i : Nat) : Ty := if i < k then s i else .con (i - k + k₂)

/-- A replacement of the right kinds -/
def Repl (K K₂ : List Kind) (s : Nat → Ty) : Prop := ∀ i k, K[i]? = some k → (s i).WF K₂ k

theorem con_WF {K : List Kind} {j : Nat} {k : Kind} (h : K[j]? = some k) : (Ty.con j).WF K k := by
  cases k with
  | ty | con => exact h
  | row ls => exact ⟨ls, h, fun _ h => h⟩

theorem Repl.up {K K₂ : List Kind} {s : Nat → Ty} (h : Repl K K₂ s) (ns : List Kind) : Repl (K ++ ns) (K₂ ++ ns) (up K.length K₂.length s) := by
  intro i k hi
  unfold Principal.up
  split
  · next hlt => rw [List.getElem?_append_left hlt] at hi; exact (h i k hi).weaken ns
  · next hlt =>
    rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
    exact con_WF (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hi)

namespace Ty

theorem subst_congr {K : List Kind} {s s' : Nat → Ty} (h : ∀ i, i < K.length → s i = s' i) : ∀ {t : Ty} {k : Kind} {o : Bool}, t.WF K k o → t.subst s = t.subst s'
  | .int, _, _, _ | .bool, _, _, _ | .nil, _, _, _ | .bv, _, _, _ => rfl
  | .con i, .ty, _, h' | .con i, .con, _, h' => h i (List.getElem?_eq_some_iff.mp h').1
  | .con i, .row _, _, ⟨_, h', _⟩ => h i (List.getElem?_eq_some_iff.mp h').1
  | .arr _ _, .ty, _, h' => by simp only [subst, subst_congr h h'.1, subst_congr h h'.2]
  | .typ a, .ty, _, h' => by simp only [subst, subst_congr (t := a) h h']
  | .rcd r, .ty, _, h' => by simp only [subst, subst_congr (t := r) h h']
  | .cons l a r, .row ls, _, h' => by simp only [subst, subst_congr h h'.2.1, subst_congr h h'.2.2.1]
  | .app i a, .ty, _, h' => by simp only [subst, subst_congr h h'.2, h i (List.getElem?_eq_some_iff.mp h'.1).1]
  | .lam b, .con, _, h' => by simp only [subst, subst_congr (t := b) h h']

theorem subst_subst {K K₂ K₃ : List Kind} {s s' : Nat → Ty} (hs : Repl K K₂ s) (hs' : Repl K₂ K₃ s') : ∀ {t : Ty} {k : Kind} {o : Bool}, t.WF K k o →
    (t.subst s).subst s' = t.subst fun i => (s i).subst s'
  | .int, _, _, _ | .bool, _, _, _ | .nil, _, _, _ | .con _, _, _, _ | .bv, _, _, _ => rfl
  | .arr _ _, .ty, _, h => by simp only [subst, subst_subst hs hs' h.1, subst_subst hs hs' h.2]
  | .typ a, .ty, _, h => by simp only [subst, subst_subst (t := a) hs hs' h]
  | .rcd r, .ty, _, h => by simp only [subst, subst_subst (t := r) hs hs' h]
  | .app i a, .ty, _, h => by simp only [subst]; rw [subst_appTy hs' (hs i _ h.1), subst_subst hs hs' h.2]
  | .lam b, .con, _, h => by simp only [subst, subst_subst (t := b) hs hs' h]
  | .cons l a r, .row ls, _, h => by
    rw [subst, insert_subst _ (look_of_WF (subst_WF hs h.2.2.1) List.mem_cons_self), subst_subst hs hs' h.2.1, subst_subst hs hs' h.2.2.1, subst]

theorem look_subst {K K₂ : List Kind} {s : Nat → Ty} (hs : Repl K K₂ s) {l : String} {a r : Ty} {ls : List String} (hw : r.WF K (.row ls)) (h : r.look l = some a) :
    (r.subst s).look l = some (a.subst s) := by
  have hw' := WF_look hw h
  rw [← insert_look_without hw h, insert_subst s (look_of_WF hw'.2.2 List.mem_cons_self), look_insert (look_of_WF (subst_WF hs hw'.2.2) List.mem_cons_self)]

theorem follow_subst {K K₂ : List Kind} {s : Nat → Ty} (hs : Repl K K₂ s) : ∀ (ls : List String) {u t : Ty}, u.WF K .ty → u.follow ls = some t → (u.subst s).follow ls = some (t.subst s)
  | [], u, t, _, h => by simp only [follow, Option.some.injEq] at h; subst h; rfl
  | l :: ls, u, t, hw, h => by
    cases u with
    | rcd r =>
      simp only [follow, Option.bind_eq_some_iff] at h
      obtain ⟨a, h₁, h₂⟩ := h
      simp only [subst, follow, Option.bind_eq_some_iff]
      exact ⟨_, look_subst hs (ls := []) hw h₁, follow_subst hs ls (WF_look (ls := []) hw h₁).2.1 h₂⟩
    | _ => simp [follow] at h

theorem without_subst {K K₂ : List Kind} {s : Nat → Ty} (hs : Repl K K₂ s) : ∀ (ls : List String) {r : Ty} {ls₀ : List String}, ls.Nodup → r.WF K (.row ls₀) →
    (∀ l ∈ ls, (r.look l).isSome) → (r.subst s).without ls = (r.without ls).subst s
  | [], r, _, _, _, _ => by simp only [without_nil]
  | l :: ls, r, ls₀, hn, hw, h => by
    have hn := List.nodup_cons.mp hn
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (h l List.mem_cons_self)
    have hw' := (WF_look hw ha).2.2
    have e : ∀ t : Ty, t.without (l :: ls) = (t.without [l]).without ls := fun t => by rw [without_without]; rfl
    have ih := without_subst hs ls hn.2 hw' fun l' h' => by
      rw [look_without, ite_eq_right (by simpa using fun e : l' = l => hn.1 (e ▸ h'))]; exact h l' (List.mem_cons_of_mem _ h')
    rw [e, e, ← ih]; congr 1
    conv => lhs; rw [← insert_look_without hw ha]
    rw [insert_subst s (look_of_WF hw' List.mem_cons_self), without_insert (look_of_WF (subst_WF hs hw') List.mem_cons_self)]

end Ty

namespace Den

theorem subst_congr {K : List Kind} {s s' : Nat → Ty} (h : ∀ i, i < K.length → s i = s' i) : ∀ {d : Den}, d.WF K → d.subst s = d.subst s'
  | .sm t, hw => by simp only [subst, Ty.subst_congr (t := t) h hw]
  | .mod r b, hw => by simp only [subst, Ty.subst_congr h hw.1, subst_congr h hw.2]
  | .fct _ _ Γ, hw => by simp only [subst, subst_congr (d := Γ) h hw.2]
  | .poly _ _ _, hw => by simp only [subst, subst_congr h hw.1, subst_congr h hw.2]
  | .nil, _ => rfl
  | .bind _ _, hw => by simp only [subst, subst_congr h hw.1, subst_congr h hw.2]
  | .field _ _ _, hw => by simp only [subst, subst_congr h hw.2.1, subst_congr h hw.2.2]

theorem subst_subst {K K₂ K₃ : List Kind} {s s' : Nat → Ty} (hs : Repl K K₂ s) (hs' : Repl K₂ K₃ s') : ∀ {d : Den}, d.WF K → (d.subst s).subst s' = d.subst fun i => (s i).subst s'
  | .sm t, hw => by simp only [subst, Ty.subst_subst (t := t) hs hs' hw]
  | .mod r b, hw => by simp only [subst, Ty.subst_subst hs hs' hw.1, subst_subst hs hs' hw.2]
  | .fct _ _ Γ, hw => by simp only [subst, subst_subst (d := Γ) hs hs' hw.2]
  | .poly _ _ _, hw => by simp only [subst, subst_subst hs hs' hw.1, subst_subst hs hs' hw.2]
  | .nil, _ => rfl
  | .bind _ _, hw => by simp only [subst, subst_subst hs hs' hw.1, subst_subst hs hs' hw.2]
  | .field _ _ _, hw => by simp only [subst, subst_subst hs hs' hw.2.1, subst_subst hs hs' hw.2.2]

theorem subst_id {K : List Kind} {s : Nat → Ty} (h : ∀ i, i < K.length → s i = .con i) : ∀ {d : Den}, d.WF K → d.subst s = d
  | .sm t, hw => by simp only [subst, Ty.subst_id (t := t) h hw]
  | .mod r b, hw => by simp only [subst, Ty.subst_id h hw.1, subst_id h hw.2]
  | .fct _ _ Γ, hw => by simp only [subst, subst_id (d := Γ) h hw.2]
  | .poly _ _ _, hw => by simp only [subst, subst_id h hw.1, subst_id h hw.2]
  | .nil, _ => rfl
  | .bind _ _, hw => by simp only [subst, subst_id h hw.1, subst_id h hw.2]
  | .field _ _ _, hw => by simp only [subst, subst_id h hw.2.1, subst_id h hw.2.2]

theorem look_subst (s : Nat → Ty) {l : String} : ∀ (b : Den), (b.subst s).look l = (b.look l).map (subst s)
  | .field l' d b => by by_cases e : l = l' <;> simp [subst, look, e, look_subst s b]
  | .sm _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .bind _ _ => rfl

theorem without_subst (s : Nat → Ty) {l : String} : ∀ (b : Den), (b.subst s).without l = (b.without l).subst s
  | .field l' d b => by by_cases e : l = l' <;> simp [subst, without, e, without_subst s b]
  | .sm _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .bind _ _ => rfl

theorem isMod_subst {d : Den} {r : Ty} {b : Den} (s : Nat → Ty) (h : d.IsMod r b) : (d.subst s).IsMod (r.subst s) (b.subst s) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, h⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, fun e => h (by cases b <;> first | rfl | cases e)⟩

theorem small_iff_subst (s : Nat → Ty) (d : Den) : (d.subst s).IsSmall ↔ d.IsSmall := by cases d <;> exact Iff.rfl

end Den

theorem envOf_subst (s : Nat → Ty) {Γ : Den} {x : Nat} {S : List Kind → Ty → Prop} {K : List Kind} {u : Ty} (h : (envOf Γ)[x]? = some (.val S)) (h' : S K u) :
    ∃ S', (envOf (Γ.subst s))[x]? = some (.val S') ∧ ∀ K₂, S' K₂ (u.subst s) := by
  induction Γ generalizing x with
  | bind d Γ _ ih =>
    cases x with
    | zero =>
      simp only [envOf, List.getElem?_cons_zero, Option.some.injEq, Entry.val.injEq] at h; subst h
      exact ⟨_, rfl, fun _ => by rw [view_subst, show d.view = some u from h']; rfl⟩
    | succ x => simp only [envOf, List.getElem?_cons_succ] at h; exact ih h
  | _ => simp [envOf] at h

section
variable {K K₂ : List Kind} {s : Nat → Ty} {Γ : Den}

theorem view_of_env {x : Nat} {S : List Kind → Ty → Prop} {u : Ty} (hΓ : Γ.WF K) (h : (envOf Γ)[x]? = some (.val S)) (h' : S K u) : u.WF K .ty := by
  obtain ⟨E, h₁, h₂⟩ := Option.bind_eq_some_iff.mp (envOf_get h h')
  exact Den.view_WF (Den.get_WF hΓ h₁) h₂

/-- `s` on the environment, and `s'` on types that may use more constants -/
theorem Is_subst (hs : Repl K K₂ s) (hΓ : Γ.WF K) {ps ps₂ : List Kind} {s' : Nat → Ty} (hs' : Repl (K ++ ps) ps₂ s') (he : ∀ i, i < K.length → s' i = s i) {own : Nat → Ty} :
    ∀ (w : WTy) {t : Ty} {k : Kind}, t.WF (K ++ ps) k → w.Is K (envOf Γ) own t → w.Is K₂ (envOf (Γ.subst s)) (fun j => (own j).subst s') (t.subst s')
  | .int, t, _, _, h | .bool, t, _, _, h | .nil, t, _, _, h => by rw [show t = _ from h]; rfl
  | .own j, t, _, _, h => by rw [show t = _ from h]; rfl
  | .path x ls, t, _, _, ⟨S, u, h₁, h₂, h₃⟩ => by
    obtain ⟨S', h₄, h₅⟩ := envOf_subst s h₁ h₂
    have hu := view_of_env hΓ h₁ h₂
    have h₆ := follow_subst hs ls hu h₃
    refine ⟨S', _, h₄, h₅ K₂, ?_⟩
    rw [h₆]
    have ht : t.WF K .ty := by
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
      exact this ls u (.typ t) hu h₃
    simp only [subst]; rw [Ty.subst_congr (fun i hi => (he i hi).symm) ht]
  | .arr a b, t, .ty, hw, ⟨t₁, t₂, e, h₁, h₂⟩ => by subst e; exact ⟨_, _, rfl, Is_subst hs hΓ hs' he a hw.1 h₁, Is_subst hs hΓ hs' he b hw.2 h₂⟩
  | .typ a, t, .ty, hw, ⟨t₁, e, h₁⟩ => by subst e; exact ⟨_, rfl, Is_subst hs hΓ hs' he a (t := t₁) (k := .ty) hw h₁⟩
  | .rcd a, t, .ty, hw, ⟨t₁, e, h₁⟩ => by subst e; exact ⟨_, rfl, Is_subst hs hΓ hs' he a (t := t₁) (k := .row []) hw h₁⟩
  | .cons l a r, t, .row ls, hw, ⟨t₁, t₂, e, h₁, h₂⟩ => by
    subst e
    have hi := WF_of_insert hw
    exact ⟨_, _, insert_subst s' (look_of_WF hi.2.2 List.mem_cons_self), Is_subst hs hΓ hs' he a hi.2.1 h₁, Is_subst hs hΓ hs' he r hi.2.2 h₂⟩
  | .cons l a r, t, .ty, hw, ⟨t₁, t₂, e, h₁, h₂⟩ | .cons l a r, t, .con, hw, ⟨t₁, t₂, e, h₁, h₂⟩ => by
    subst e; exfalso; cases t₂ with
    | cons m c r => by_cases h : l < m <;> simp [Ty.insert, h, WF] at hw
    | _ => simp [Ty.insert, WF] at hw

theorem Row_subst (hs : Repl K K₂ s) (hΓ : Γ.WF K) {ps ps₂ : List Kind} {s' : Nat → Ty} (hs' : Repl (K ++ ps) ps₂ s') (he : ∀ i, i < K.length → s' i = s i) {own : Nat → Ty} {tail : Ty} :
    ∀ (w : WTy) {t : Ty} {ls : List String}, t.WF (K ++ ps) (.row ls) → w.Row K (envOf Γ) own tail t →
      w.Row K₂ (envOf (Γ.subst s)) (fun j => (own j).subst s') (tail.subst s') (t.subst s')
  | .cons l a r, t, ls, hw, ⟨t₁, t₂, e, h₁, h₂⟩ => by
    subst e
    have hi := WF_of_insert hw
    exact ⟨_, _, insert_subst s' (look_of_WF hi.2.2 List.mem_cons_self), Is_subst hs hΓ hs' he a hi.2.1 h₁, Row_subst hs hΓ hs' he r hi.2.2 h₂⟩
  | .int, t, _, _, h | .bool, t, _, _, h | .own _, t, _, _, h | .path _ _, t, _, _, h | .arr _ _, t, _, _, h | .typ _, t, _, _, h | .rcd _, t, _, _, h
  | .nil, t, _, _, h => by rw [show t = _ from h]; rfl

theorem Fits_subst (hs : Repl K K₂ s) (hΓ : Γ.WF K) {own : Nat → Ty} : ∀ (w : WTy) {t : Ty} {k : Kind}, t.WF K k → w.Fits K (envOf Γ) own t →
    w.Fits K₂ (envOf (Γ.subst s)) (fun j => (own j).subst s) (t.subst s)
  | .arr a b, t, .ty, hw, ⟨t₁, t₂, e, h₁, h₂⟩ => by subst e; exact ⟨_, _, rfl, is a hw.1 h₁, Fits_subst hs hΓ b hw.2 h₂⟩
  | .rcd r, t, .ty, hw, ⟨t₁, e, h₁⟩ => by subst e; exact ⟨_, rfl, Fits_subst hs hΓ r (t := t₁) (k := .row []) hw h₁⟩
  | .nil, _, _, _, _ => trivial
  | .cons l a r, t, k, hw, ⟨⟨t₁, h₁, h₂⟩, h₃⟩ => by
    obtain ⟨ls, rfl⟩ := kind_of_look hw (by rw [h₁]; rfl)
    exact ⟨⟨_, Ty.look_subst hs hw h₁, Fits_subst hs hΓ a (WF_look hw h₁).2.1 h₂⟩, Fits_subst hs hΓ r hw h₃⟩
  | .int, _, _, hw, h => is .int hw h
  | .bool, _, _, hw, h => is .bool hw h
  | .own j, _, _, hw, h => is (.own j) hw h
  | .path x ls, _, _, hw, h => is (.path x ls) hw h
  | .typ a, _, _, hw, h => is (.typ a) hw h
where
  is (w : WTy) {t : Ty} {k : Kind} (hw : t.WF K k) (h : w.Is K (envOf Γ) own t) : w.Is K₂ (envOf (Γ.subst s)) (fun j => (own j).subst s) (t.subst s) :=
    Is_subst (ps := []) hs hΓ (by simpa using hs) (fun _ _ => rfl) w (by simpa using hw) h

theorem Match_subst (hs : Repl K K₂ s) (hΓ : Γ.WF K) {g : Sig} (hg : g.WF) {own : Nat → Ty} {r : Ty} (hw : r.WF K (.row [])) (h : g.Match K (envOf Γ) (.rcd r) own) :
    g.Match K₂ (envOf (Γ.subst s)) (.rcd (r.subst s)) fun j => (own j).subst s := by
  obtain ⟨r', h₀, h₁, h₂, h₃⟩ := h
  cases h₀
  refine ⟨_, rfl, fun i l hi => Ty.look_subst hs hw (h₁ i l hi), Fits_subst hs hΓ _ hw h₂, fun ls hls => ?_⟩
  obtain ⟨h₄, h₅⟩ := h₃ ls hls
  have e := Ty.without_subst hs g.labels hg hw fun l hl => by
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hl; rw [h₁ j l hj]; rfl
    · exact Fits_labels g.fields h₂ l hl
  exact ⟨by show (own g.types.length).subst s = _; rw [h₄, e], by rw [e]; exact Ty.subst_WF hs h₅⟩

theorem typeFields_subst {ps ps₂ : List Kind} {s' : Nat → Ty} (hs' : Repl ps ps₂ s') {own : Nat → Ty} : ∀ (ts : List String) (n : Nat) {r : Ty} {ls : List String},
    (Sig.typeFields own ts n r).WF ps (.row ls) → (Sig.typeFields own ts n r).subst s' = Sig.typeFields (fun j => (own j).subst s') ts n (r.subst s') ∧ ∃ ls', r.WF ps (.row ls')
  | [], _, _, ls, h => ⟨rfl, ls, h⟩
  | l :: ts, n, r, ls, h => by
    have hi := WF_of_insert h
    obtain ⟨h₁, h₂⟩ := typeFields_subst hs' ts (n + 1) hi.2.2
    exact ⟨by rw [Sig.typeFields, insert_subst s' (look_of_WF hi.2.2 List.mem_cons_self), h₁]; rfl, h₂⟩

theorem typesOf_subst {g : Sig} (hg : g.WF) {ps ps₂ : List Kind} {s' : Nat → Ty} (hs' : Repl ps ps₂ s') {own : Nat → Ty} (ho : ∀ j, j < g.types.length → (own j).WF ps .ty) :
    (typesOf g own).subst s' = typesOf g fun j => (own j).subst s' := by
  unfold typesOf
  rw [Den.subst, Ty.subst, (typeFields_subst hs' g.types 0 (ls := []) (typeFields_WF g.types 0 [] (types_nodup hg) (by simp) fun j hj => by rw [Nat.zero_add]; exact ho j hj)).1]; rfl

theorem funs_subst {Γ₁ : Den} (s' : Nat → Ty) : ∀ (g : SigF), (g.funs Γ₁).subst s' = g.funs (Γ₁.subst s')
  | .base _ => rfl
  | .func l a b g => by simp only [SigF.funs, Den.subst, funs_subst s' g]

theorem up_old {k k₂ : Nat} {s : Nat → Ty} (i : Nat) (h : i < k) : up k k₂ s i = s i := by simp [up, h]
theorem up_new {k k₂ : Nat} {s : Nat → Ty} (j : Nat) : up k k₂ s (k + j) = .con (k₂ + j) := by
  simp only [up, show ¬ k + j < k by omega, ite_false]; congr 1; omega

theorem SelfF_subst (hs : Repl K K₂ s) (hΓ : Γ.WF K) {g : SigF} (hg : g.WF) {p : Den} (h : SelfF g K Γ p) :
    SelfF g K₂ (Γ.subst s) (p.subst (up K.length K₂.length s)) := by
  obtain ⟨r, ⟨r₀, h₁, h₁'⟩, h₂, h₃⟩ := h
  have hs' := hs.up g.kinds
  have hw := h₂.wf.mp h₃
  cases h₁'
  obtain ⟨e₁, ls, hw₀⟩ := typeFields_subst hs' g.sig.types 0 hw.1
  have eo : (fun j => (Ty.con (K.length + j)).subst (up K.length K₂.length s)) = fun j => .con (K₂.length + j) := funext fun j => up_new j
  rw [eo] at e₁
  have eΓ : Γ.subst (up K.length K₂.length s) = Γ.subst s := Den.subst_congr up_old hΓ
  have h₄ := Row_subst hs hΓ (ps := g.sig.kinds) hs' up_old g.sig.fields hw₀ h₁
  rw [eo] at h₄
  refine ⟨(Sig.typeFields (fun i => .con (K.length + i)) g.sig.types 0 r₀).subst (up K.length K₂.length s), ⟨r₀.subst (up K.length K₂.length s), ?_, by rw [e₁]⟩,
    ?_, Den.subst_WF hs' h₃⟩
  · cases hr : g.sig.rest with
    | none => rw [hr] at h₄; exact h₄
    | some _ => rw [hr] at h₄; simp only [Option.isSome_some, ite_true, Ty.subst] at h₄ ⊢; rw [up_new] at h₄; exact h₄
  · have := Den.isMod_subst (up K.length K₂.length s) h₂
    rwa [funs_subst, Den.subst, typesOf_subst hg.1 hs' (own_wf g.sig K), eo, eΓ] at this

end

/-! ## The step -/

def Subst : Rel where
  has e K Γ ns d := Typing.has e K Γ ns d ∧ ∀ (K₂ : List Kind) (s : Nat → Ty), Repl K K₂ s → Γ.WF K → Typing.has e K₂ (Γ.subst s) ns (d.subst (up K.length K₂.length s))
  mat g K Γ a own := Sound.mat g K Γ a own ∧ ∀ (K₂ : List Kind) (s : Nat → Ty), Repl K K₂ s → Γ.WF K → g.WF → a.WF K →
    Typing.mat g K₂ (Γ.subst s) (a.subst s) fun j => (own j).subst s

theorem subst_le : Subst.Le Typing := ⟨fun _ _ _ _ _ h => h.1, fun _ _ _ _ _ h => h.1.1⟩

section
variable {K K₂ : List Kind} {s : Nat → Ty} {Γ : Den}

theorem call_WF {F a d : Den} {ns : List Kind} (h : Call Typing F K a ns d) (hF : F.WF K) (ha : a.WF K) : d.WF (K ++ ns) := by
  obtain ⟨g, e, Γ₀, rfl, own, p, b, h₁, h₂, h₃, rfl⟩ := h
  exact Den.subst_WF (fill_WF ((typing_sound.2 _ _ _ _ _ h₁).2.1 ha)) (typing_WF h₃ ⟨h₂.choose_spec.2.2, hF.2.weaken _⟩)

theorem call_subst {F a d : Den} {ns : List Kind} (h : Call Subst F K a ns d) (hF : F.WF K) (ha : a.WF K) (hs : Repl K K₂ s) :
    Call Typing (F.subst s) K₂ (a.subst s) ns (d.subst (up K.length K₂.length s)) := by
  obtain ⟨g, e, Γ₀, rfl, own, p, b, h₁, h₂, h₃, rfl⟩ := h
  have ho := h₁.1.2.1 ha
  have hp : p.WF (K ++ g.kinds) := h₂.choose_spec.2.2
  have hΓ := hF.2.weaken g.kinds
  have hwb : b.WF (K ++ g.kinds ++ ns) := typing_WF h₃.1 ⟨hp, hΓ⟩
  have hs' := hs.up g.kinds
  refine ⟨g, e, _, rfl, _, _, b.subst (up (K ++ g.kinds).length (K₂ ++ g.kinds).length (up K.length K₂.length s)), h₁.2 K₂ s hs hF.2 hF.1 ha, SelfF_subst hs hF.2 hF.1 h₂, ?_, ?_⟩
  · have := h₃.2 _ _ hs' ⟨hp, hΓ⟩
    rwa [Den.subst, Den.subst_congr up_old hF.2] at this
  · rw [Den.subst_subst (fill_WF ho) (hs.up ns) hwb, Den.subst_subst (hs'.up ns) (fill_WF fun j k hj => Ty.subst_WF hs (ho j k hj)) hwb]
    refine Den.subst_congr (fun i hi => ?_) hwb
    simp only [List.length_append] at hi ⊢
    by_cases h₄ : i < K.length
    · simp only [fill, h₄, ite_true, Ty.subst]
      rw [up_old i h₄, up_old i (by omega), up_old i h₄]
      obtain ⟨k, hk⟩ : ∃ k, K[i]? = some k := ⟨_, List.getElem?_eq_getElem h₄⟩
      exact (Ty.subst_id (fun j hj => by simp [fill, hj]) (hs i k hk)).symm
    · by_cases h₅ : i < K.length + g.kinds.length
      · simp only [fill, h₄, h₅, ite_true, ite_false]
        obtain ⟨j, rfl⟩ : ∃ j, i = K.length + j := ⟨i - K.length, by omega⟩
        rw [up_old _ h₅, up_new, Nat.add_sub_cancel_left]
        simp only [Ty.subst, fill, show ¬ K₂.length + j < K₂.length by omega, show K₂.length + j < K₂.length + g.kinds.length by omega, ite_true, ite_false, Nat.add_sub_cancel_left]
        exact Ty.subst_congr up_old (ho j _ (List.getElem?_eq_getElem (by omega)))
      · simp only [fill, h₄, h₅, ite_false]
        obtain ⟨j, rfl⟩ : ∃ j, i = K.length + g.kinds.length + j := ⟨i - (K.length + g.kinds.length), by omega⟩
        rw [up_new, show K.length + g.kinds.length + j - g.kinds.length = K.length + j by omega]
        simp only [Ty.subst]
        rw [up_new]
        simp only [fill, show ¬ K₂.length + g.kinds.length + j < K₂.length by omega,
          show ¬ K₂.length + g.kinds.length + j < K₂.length + g.kinds.length by omega, ite_false]
        congr 1; omega

theorem funs_subst_mat {big : Den} (hs : Repl K K₂ s) (hΓ : Γ.WF K) (hb : big.WF K) : ∀ {g : SigF}, MatFuns Subst K Γ big g → MatFuns Typing K₂ (Γ.subst s) (big.subst s) g
  | .base _, _ => trivial
  | .func l a b g, ⟨⟨F, p, ms, d, own, h₁, ha, hb', h₂, h₃, h₄⟩, h₅⟩ => by
    have hF := Den.look_WF hb h₁
    have hp : p.WF (K ++ a.kinds) := h₂.choose_spec.2.2
    have hs' := hs.up a.kinds
    have h₃' : Call Typing F (K ++ a.kinds) p ms d := Call_mono subst_le h₃
    have hd := call_WF h₃' (hF.weaken _) hp
    have h₆ := call_subst h₃ (hF.weaken _) hp hs'
    rw [Den.subst_congr up_old hF] at h₆
    have h₇ := h₄.2 _ _ (hs'.up ms) ⟨hp.weaken _, (hΓ.weaken _).weaken _⟩ hb' hd
    refine ⟨⟨_, _, ms, _, fun j => (own j).subst (up (K ++ a.kinds).length (K₂ ++ a.kinds).length (up K.length K₂.length s)), by rw [Den.look_subst, h₁]; rfl, ha, hb', SelfF_subst hs hΓ ha h₂, h₆, ?_⟩, funs_subst_mat hs hΓ hb h₅⟩
    rwa [Den.subst, Den.subst_congr (fun i hi => up_old i hi) hp,
      Den.subst_congr (fun i hi => (up_old i (by simp; omega)).trans (up_old i hi)) hΓ] at h₇

theorem subst_step : (Step Subst).Le Subst := by
  constructor
  · intro e K Γ ns d h
    have hT : Typing.has e K Γ ns d := typing_intro.1 _ _ _ _ _ ((Step_mono subst_le).1 _ _ _ _ _ h)
    refine ⟨hT, fun K₂ s hs hΓ => typing_intro.1 _ _ _ _ _ ?_⟩
    -- types that do not mention new abstract types
    have old : ∀ {ns : List Kind} {d : Den}, d.WF K → d.subst (up K.length K₂.length s) = d.subst s := fun hd => Den.subst_congr up_old hd
    have oldt : ∀ {t : Ty} {k : Kind}, t.WF K k → t.subst (up K.length K₂.length s) = t.subst s := fun ht => Ty.subst_congr up_old ht
    have hw := typing_WF hT hΓ
    cases e with
    | var x =>
      obtain ⟨rfl, E, h₁, h₂⟩ := h
      have hE := Den.get_WF hΓ h₁
      refine ⟨rfl, _, by rw [get_subst, h₁]; rfl, ?_⟩
      rcases h₂ with ⟨e, Γ₀, a, rfl, h₃⟩ | ⟨h₃, rfl⟩
      · exact .inl ⟨e, _, _, rfl, h₃.2 K₂ s hs hE.1⟩
      · refine .inr ⟨fun e Γ₀ a h => ?_, old (ns := []) hE⟩
        cases d <;> first | exact h₃ _ _ _ rfl | cases h
    | int => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
    | bool => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
    | emp => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
    | lam e =>
      obtain ⟨rfl, a, b, ms, rfl, ha, h₁, hb⟩ := h
      have h₂ := h₁.2 K₂ s hs ⟨ha, hΓ⟩
      rw [old (ns := []) (d := .sm b) hb] at h₂
      exact ⟨rfl, a.subst s, b.subst s, ms, by simp only [Den.subst, Ty.subst, oldt ha, oldt hb], Ty.subst_WF hs ha, h₂, Ty.subst_WF hs hb⟩
    | app f e =>
      rcases h with ⟨rfl, a, b, ms, ms', rfl, h₁, hw', h₂⟩ | ⟨F, a, ms, ms', h₁, hF, h₂, ha, h₃⟩
      · have h₃ := h₁.2 K₂ s hs hΓ
        have h₄ := h₂.2 K₂ s hs hΓ
        rw [old (ns := []) (d := .sm (.arr a b)) hw'] at h₃
        rw [old (ns := []) (d := .sm a) hw'.1] at h₄
        exact .inl ⟨rfl, a.subst s, b.subst s, ms, ms', by simp only [Den.subst, oldt hw'.2], h₃, ⟨Ty.subst_WF hs hw'.1, Ty.subst_WF hs hw'.2⟩, h₄⟩
      · have h₄ := h₁.2 K₂ s hs hΓ
        have h₅ := h₂.2 K₂ s hs hΓ
        rw [old (ns := []) hF] at h₄
        rw [old (ns := []) ha] at h₅
        exact .inr ⟨_, _, ms, ms', h₄, Den.subst_WF hs hF, h₅, Den.subst_WF hs ha, call_subst h₃ hF ha hs⟩
    | ext e l e' =>
      obtain ⟨rfl, m, r, big, a, ms, ms', h₁, hm, hwm, hr, hl, h₂, ha, hd⟩ := h
      have h₃ := h₁.2 K₂ s hs hΓ
      have h₄ := h₂.2 K₂ s hs hΓ
      rw [old (ns := []) hwm] at h₃
      rw [old (ns := []) ha] at h₄
      rw [old (ns := []) (by simpa using hw)]
      refine ⟨rfl, _, _, _, _, ms, ms', h₃, Den.isMod_subst s hm, Den.subst_WF hs hwm, by rw [Den.subst_labels]; exact Ty.subst_WF hs hr,
        by rw [Den.subst_labels]; exact hl, h₄, Den.subst_WF hs ha, ?_⟩
      rcases hd with ⟨t, rfl, hd⟩ | ⟨h₅, hd⟩
      · refine .inl ⟨t.subst s, rfl, ?_⟩
        rw [← insert_subst s (look_of_WF hr List.mem_cons_self)]; exact Den.isMod_subst s hd
      · exact .inr ⟨fun h => h₅ ((Den.small_iff_subst s a).mp h), Den.isMod_subst s hd⟩
    | drop e l =>
      obtain ⟨rfl, m, r, big, ms, h₁, hm, hwm, hd⟩ := h
      have h₃ := h₁.2 K₂ s hs hΓ
      rw [old (ns := []) hwm] at h₃
      rw [old (ns := []) (by simpa using hw)]
      refine ⟨rfl, _, _, _, ms, h₃, Den.isMod_subst s hm, Den.subst_WF hs hwm, ?_⟩
      rcases hd with ⟨t, r', rfl, hr, ht, hd⟩ | ⟨h₅, hd⟩
      · exact .inl ⟨t.subst s, r'.subst s, insert_subst s (look_of_WF hr List.mem_cons_self), by rw [Den.subst_labels]; exact Ty.subst_WF hs hr, Ty.subst_WF hs ht, Den.isMod_subst s hd⟩
      · refine .inr ⟨by rw [Den.look_subst]; simpa using h₅, ?_⟩
        rw [Den.without_subst]; exact Den.isMod_subst s hd
    | dot e l =>
      obtain ⟨rfl, m, r, big, ms, h₁, hm, hwm, hd⟩ := h
      have h₃ := h₁.2 K₂ s hs hΓ
      rw [old (ns := []) hwm] at h₃
      rw [old (ns := []) (by simpa using hw)]
      refine ⟨rfl, _, _, _, ms, h₃, Den.isMod_subst s hm, Den.subst_WF hs hwm, ?_⟩
      rcases hd with ⟨t, h₅, rfl⟩ | h₅
      · exact .inl ⟨_, Ty.look_subst hs (hm.wf.mp hwm).1 h₅, rfl⟩
      · exact .inr (by rw [Den.look_subst, h₅]; rfl)
    | typ w =>
      obtain ⟨rfl, a, rfl, h₁, ha⟩ := h
      exact ⟨rfl, a.subst s, by simp only [Den.subst, Ty.subst, oldt ha],
        Is_subst (ps := []) (own := fun _ => .nil) hs hΓ (by simpa using hs) (fun _ _ => rfl) w (k := .ty) (by simpa using ha) h₁, Ty.subst_WF hs ha⟩
    | «seal» e g =>
      obtain ⟨rfl, hg, a, own, ms, h₁, ha, h₂, h₃⟩ := h
      have h₄ := h₁.2 K₂ s hs hΓ
      rw [old (ns := []) ha] at h₄
      exact ⟨rfl, hg, _, _, ms, h₄, Den.subst_WF hs ha, h₂.2 K₂ s hs hΓ hg ha, SelfF_subst hs hΓ hg h₃⟩
    | any g => exact ⟨h.1, h.2.1, SelfF_subst hs hΓ h.2.1 h.2.2⟩
    | ref e =>
      obtain ⟨rfl, a, ms, rfl, h₁, ha⟩ := h
      have h₂ := h₁.2 K₂ s hs hΓ
      rw [old (ns := []) (d := .sm a) ha] at h₂
      exact ⟨rfl, a.subst s, ms, by simp only [Den.subst, refT_subst, oldt ha], h₂, Ty.subst_WF hs ha⟩
    | fn g e =>
      obtain ⟨rfl, rfl, hg, p, ms, b, h₁, h₂⟩ := h
      have hp : p.WF (K ++ g.kinds) := h₁.choose_spec.2.2
      have h₃ := h₂.2 _ _ (hs.up g.kinds) ⟨hp, hΓ.weaken _⟩
      rw [Den.subst, Den.subst_congr up_old hΓ] at h₃
      exact ⟨rfl, by simp only [Den.subst, Den.subst_congr up_old hΓ], hg, _, ms, _, SelfF_subst hs hΓ hg h₁, h₃⟩
    | let_ e e' =>
      simp only [Step] at h ⊢
      split at h
      · next hv =>
        rw [ite_eq_left hv]
        obtain ⟨a, h₁, h₂⟩ := h
        have ha : a.WF K := by have := typing_WF h₁.1 hΓ; simpa using this
        have h₃ := h₁.2 K₂ s hs hΓ
        rw [old (ns := []) ha] at h₃
        exact ⟨_, h₃, h₂.2 K₂ s hs ⟨⟨hΓ, ha⟩, hΓ⟩⟩
      · next hv =>
        rw [ite_eq_right hv]
        obtain ⟨ms, a, ns', rfl, h₁, h₂⟩ := h
        have ha := typing_WF h₁.1 hΓ
        have h₃ := h₂.2 _ _ (hs.up ms) ⟨ha, hΓ.weaken _⟩
        rw [Den.subst, Den.subst_congr up_old hΓ] at h₃
        have e : up K.length K₂.length s = up (K ++ ms).length (K₂ ++ ms).length (up K.length K₂.length s) := funext fun i => by
          simp only [up, List.length_append]
          split <;> split <;> first | rfl | (congr 1; omega) | omega
        rw [← e] at h₃
        exact ⟨ms, _, ns', rfl, h₁.2 K₂ s hs hΓ, h₃⟩
  · intro g K Γ a own h
    have hle : Subst.Le Sound := ⟨fun e K Γ ns d h => typing_sound.1 _ _ _ _ _ h.1, fun s K Γ d own h => h.1⟩
    refine ⟨mat_sound ((Step_mono hle).2 _ _ _ _ _ h), fun K₂ s hs hΓ hg ha => typing_intro.2 _ _ _ _ _ ?_⟩
    obtain ⟨r, big, h₁, h₂, h₃, h₄⟩ := h
    have hw := h₁.wf.mp ha
    have hwr : r.WF K (.row []) := hw.1.mono_row (by simp)
    refine ⟨_, _, Den.isMod_subst s h₁, Match_subst hs hΓ hg.1 hwr h₂, by rw [Den.subst_labels]; exact h₃, ?_⟩
    have ho : ∀ j, j < g.sig.types.length → (own j).WF K .ty := fun j hj => Match_fit hwr h₂ j _ (kinds_types hj)
    have := funs_subst_mat (Γ := .bind (typesOf g.sig own) Γ) hs ⟨typesOf_WF hg.1 ho, hΓ⟩ hw.2 h₄
    rwa [Den.subst, typesOf_subst hg.1 hs ho] at this

end

theorem typing_subst {e : ExpF} {K K₂ : List Kind} {Γ : Den} {ns : List Kind} {d : Den} {s : Nat → Ty} (h : Typing.has e K Γ ns d) (hs : Repl K K₂ s) (hΓ : Γ.WF K) :
    Typing.has e K₂ (Γ.subst s) ns (d.subst (up K.length K₂.length s)) :=
  ((typing_le subst_step).1 _ _ _ _ _ h).2 K₂ s hs hΓ

end OneML.Principal
