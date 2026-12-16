import RowModules.Join2bDefined

/-!
# The solver's bindings are acyclic (J4 2b, definedness step 2)

* **Structure** (`BindInv`): keys are distinct, and the tail of each binding was unbound when
  the binding was added: it is bound, if at all, by a later binding (closer to the head of the
  list). The solver keeps this (`solveRowsB_inv`). It needs no sharing σ.
* **Resolution** (`resolveR_full`): following tails then reaches an unbound tail within
  `|φ| + 1` steps, and more fuel changes nothing.
* **Components** (later): under a sharing σ, a bound row occurring in a component of another's
  resolved binding is strictly smaller under σ, so `RBind.rows` reaches its fixpoint.
-/

namespace RowModules

/-! ## The shape of one step -/

/-- What one unification step adds: nothing, one binding of a resolved flexible tail to the
other resolved tail, or two bindings of both resolved tails to a fresh row. -/
theorem unifyRowsB_shape {flex : Nat → Bool} {φ φ' : RBind} {c c' : Nat} {a b : FRow}
    {ps : List (Sig2 × Sig2)} (h : unifyRowsB flex φ c a b = some (φ', ps, c')) :
    (φ' = φ ∧ c' = c) ∨
    (∃ v d t, φ' = (v, d, t) :: φ ∧ c' = c ∧ flex v = true ∧
      ((some v = (φ.resolve a.1 a.2).2 ∧ t = (φ.resolve b.1 b.2).2) ∨
        (some v = (φ.resolve b.1 b.2).2 ∧ t = (φ.resolve a.1 a.2).2)) ∧ t ≠ some v) ∨
    (∃ v w d₁ d₂, φ' = (w, d₁, some c) :: (v, d₂, some c) :: φ ∧ c' = c + 1 ∧
      flex v = true ∧ flex w = true ∧ (φ.resolve a.1 a.2).2 = some v ∧
      (φ.resolve b.1 b.2).2 = some w ∧ v ≠ w) := by
  simp only [unifyRowsB] at h
  generalize φ.resolve a.1 a.2 = R₁ at h ⊢
  generalize φ.resolve b.1 b.2 = R₂ at h ⊢
  obtain ⟨f₁, t₁⟩ := R₁
  obtain ⟨f₂, t₂⟩ := R₂
  simp only at h ⊢
  cases t₁ <;> cases t₂ <;> simp only [beq_iff_eq, Option.getD_some, Option.some.injEq,
    reduceCtorEq, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;> revert h <;>
    repeat' split
  all_goals intro h
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, -, rfl⟩ := h
       first
         | exact .inl ⟨rfl, rfl⟩
         | (refine .inr (.inl ⟨_, _, _, rfl, rfl, ?_, ?_, ?_⟩) <;> simp_all)
         | (refine .inr (.inr ⟨_, _, _, _, rfl, rfl, ?_, ?_, rfl, rfl, ?_⟩) <;> simp_all))

/-! ## The structural invariant -/

/-- Keys are distinct; the tail of the binding at index `i` is bound, if at all, at a smaller
index (a later binding). -/
structure BindInv (φ : RBind) : Prop where
  nodup : (φ.map Prod.fst).Nodup
  fwd : ∀ i j (hi : i < φ.length) (hj : j < φ.length) u, φ[i].2.2 = some u → φ[j].1 = u → j < i

/-- `t` is unbound in `φ`. -/
def Unb (φ : RBind) (t : Option Nat) : Prop := ∀ w, t = some w → φ.lookup w = none

theorem lookup_eq_none_iff {φ : RBind} {w : Nat} : φ.lookup w = none ↔ w ∉ φ.map Prod.fst := by
  induction φ with
  | nil => simp
  | cons x φ ih =>
    obtain ⟨k, b⟩ := x
    simp only [List.lookup, List.map_cons, List.mem_cons]
    by_cases e : w = k
    · subst e; simp
    · have : (w == k) = false := by simpa using e
      simp [this, ih, e]

theorem BindInv.nil : BindInv [] := ⟨by simp, fun _ _ hi => by simp at hi⟩

theorem BindInv.cons {φ : RBind} {x : Nat × List (Label × Sig2) × Option Nat} (h : BindInv φ)
    (hk : x.1 ∉ φ.map Prod.fst) (ht : ∀ u, x.2.2 = some u → u ∉ φ.map Prod.fst ∧ u ≠ x.1) :
    BindInv (x :: φ) := by
  refine ⟨List.nodup_cons.mpr ⟨hk, h.nodup⟩, fun i j hi hj u eu ej => ?_⟩
  cases i with
  | zero =>
    exfalso
    obtain ⟨hn, hne⟩ := ht u eu
    cases j with
    | zero => exact hne ej.symm
    | succ j =>
      exact hn (List.mem_map.mpr ⟨φ[j]'(by simpa using hj), List.getElem_mem _, ej⟩)
  | succ i =>
    cases j with
    | zero => exact Nat.succ_pos _
    | succ j =>
      have := h.fwd i j (by simpa using hi) (by simpa using hj) u eu ej
      omega

/-- The index of a bound row. -/
theorem lookup_index {φ : RBind} {u : Nat} {b : List (Label × Sig2) × Option Nat}
    (h : φ.lookup u = some b) : ∃ j, ∃ hj : j < φ.length, φ[j] = (u, b) :=
  List.mem_iff_getElem.mp (mem_of_lookup_eq_some h)

theorem resolveR_none (φ : RBind) : ∀ (k : Nat) (fs : List (Label × Sig2)),
    resolveR φ k fs none = (fs, none)
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- **Resolution reaches an unbound tail.** Starting from a row bound below index `i` (or
unbound), `i + 1` steps of fuel suffice, and more change nothing. -/
theorem resolveR_full {φ : RBind} (hI : BindInv φ) : ∀ (i f f' : Nat) (fs : List (Label × Sig2))
    (u : Nat), (∀ j (hj : j < φ.length), φ[j].1 = u → j < i) → i < f → i < f' →
      resolveR φ f fs (some u) = resolveR φ f' fs (some u) ∧
        Unb φ (resolveR φ f fs (some u)).2 := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro f f' fs u hu hf hf'
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨f', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    simp only [resolveR]
    cases hl : φ.lookup u with
    | none =>
      refine ⟨rfl, fun w hw => ?_⟩
      simp only [Option.some.injEq] at hw; subst hw; exact hl
    | some b =>
      obtain ⟨fs', t'⟩ := b
      obtain ⟨j, hj, ej⟩ := lookup_index hl
      have hji : j < i := hu j hj (by rw [ej])
      cases t' with
      | none =>
        simp only [resolveR_none, true_and]
        exact fun w hw => by cases hw
      | some u' =>
        have hu' : ∀ j' (hj' : j' < φ.length), φ[j'].1 = u' → j' < j :=
          fun j' hj' e => hI.fwd j j' hj hj' u' (by rw [ej]) e
        exact ih j hji f f' (fs ++ fs') u' hu' (by omega) (by omega)

/-- With the solver's fuel `|φ| + 1`, resolution reaches an unbound tail. -/
theorem resolve_unb {φ : RBind} (hI : BindInv φ) (a : FRow) : Unb φ (φ.resolve a.1 a.2).2 := by
  simp only [RBind.resolve]
  cases h : a.2 with
  | none => rw [resolveR_none]; exact fun w hw => by cases hw
  | some u =>
    exact (resolveR_full hI φ.length (φ.length + 1) (φ.length + 1) a.1 u (fun j hj _ => hj)
      (by omega) (by omega)).2

/-! ## The solver keeps the invariant -/

theorem Unb.not_mem {φ : RBind} {v : Nat} (h : Unb φ (some v)) : v ∉ φ.map Prod.fst :=
  lookup_eq_none_iff.mp (h v rfl)

/-- One step keeps the invariant, and binds only flexible rows. -/
theorem unifyRowsB_bindInv {flex : Nat → Bool} {φ φ' : RBind} {c c' : Nat} {a b : FRow}
    {ps : List (Sig2 × Sig2)} (hI : BindInv φ) (hk : ∀ x ∈ φ, flex x.1 = true)
    (fφ : FreshB c φ) (fa : FreshR c a) (fb : FreshR c b)
    (h : unifyRowsB flex φ c a b = some (φ', ps, c')) :
    BindInv φ' ∧ ∀ x ∈ φ', flex x.1 = true := by
  have u₁ := resolve_unb hI a
  have u₂ := resolve_unb hI b
  have F₁ : FreshR c (φ.resolve a.1 a.2) := resolveR_fresh fφ _ a.1 a.2 fa
  have F₂ : FreshR c (φ.resolve b.1 b.2) := resolveR_fresh fφ _ b.1 b.2 fb
  have kc : ∀ x ∈ φ.map Prod.fst, x < c := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact (fφ y hy).1
  rcases unifyRowsB_shape h with ⟨rfl, -⟩ | ⟨v, d, t, rfl, -, hv, ht, hne⟩ |
    ⟨v, w, d₁, d₂, rfl, -, hv, hw, e₁, e₂, hvw⟩
  · exact ⟨hI, hk⟩
  · have unb : Unb φ (some v) ∧ Unb φ t := by
      rcases ht with ⟨e, e'⟩ | ⟨e, e'⟩
      · rw [e, e']; exact ⟨u₁, u₂⟩
      · rw [e, e']; exact ⟨u₂, u₁⟩
    refine ⟨hI.cons unb.1.not_mem (fun u hu => ?_), fun x hx => ?_⟩
    · simp only at hu
      subst hu
      exact ⟨unb.2.not_mem, fun e => hne (by simp only at e; rw [e])⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hv
    · exact hk x hx
  · have vc : v < c := F₁.2 v (by rw [e₁]; rfl)
    have wc : w < c := F₂.2 w (by rw [e₂]; rfl)
    have uv : Unb φ (some v) := e₁ ▸ u₁
    have uw : Unb φ (some w) := e₂ ▸ u₂
    have cφ : c ∉ φ.map Prod.fst := fun hc => by have := kc c hc; omega
    have I₁ : BindInv ((v, d₂, some c) :: φ) :=
      hI.cons uv.not_mem (fun u hu => by
        simp only [Option.some.injEq] at hu; subst hu; exact ⟨cφ, by omega⟩)
    refine ⟨I₁.cons ?_ (fun u hu => ?_), fun x hx => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨fun e => hvw e.symm, uw.not_mem⟩
    · simp only [Option.some.injEq] at hu; subst hu
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨⟨by omega, cφ⟩, by omega⟩
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact hw
      · exact hv
      · exact hk x hx

/-- **The solver keeps the invariant** (on a sharing σ, which supplies the freshness facts). -/
theorem solveRowsB_bindInv {Rows : List Row2} {flex : Nat → Bool} :
    ∀ (f : Nat) (σ : Subst2) (φ : RBind) (c : Nat) (Q D : List (Row2 × Row2))
      (A : List (Nat × List (Label × Sig2) × Option Nat)) (E : List (Sig2 × Sig2))
      (φ' : RBind) (E' : List (Sig2 × Sig2)) (c' : Nat),
      RigidOk flex σ → (∀ k, c ≤ k → flex k = true) →
      SolveInv Rows φ Q D A → solveMeasure Rows D A < f →
      Resp σ φ → FreshB c φ → (∀ e ∈ Q, EqOk σ c e) → (∀ x ∈ A, ReqOk σ c x) →
      BindInv φ → (∀ x ∈ φ, flex x.1 = true) →
      solveRowsB flex f φ c Q D A E = some (φ', E', c') →
      BindInv φ' ∧ ∀ x ∈ φ', flex x.1 = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | f + 1, σ, φ, c, (r₁, r₂) :: Q, D, A, E, φ', E', c', hr, hfl, hi, hf, hφ, fφ, hQ, hA, hI, hk,
      hres => by
      obtain ⟨ag, n₁, n₂, fr₁, fr₂⟩ := hQ (r₁, r₂) List.mem_cons_self
      obtain ⟨φ₁, ps, c₁, hu, hc, σ', hb, hφ', fφ', hps, -⟩ :=
        unifyRowsB_complete hr.var hr.inj hφ fφ fr₁ fr₂ n₁ n₂ ag
      simp only [solveRowsB, hu] at hres
      obtain ⟨hI', hk'⟩ := unifyRowsB_bindInv hI hk fφ fr₁ fr₂ hu
      obtain ⟨hi', hm⟩ := hi.stepQ hu
      obtain ⟨pQ, -⟩ := pairWork_ok hps
      exact solveRowsB_bindInv f σ' φ₁ c₁ _ _ A _ φ' E' c' (hr.below hb hfl)
        (fun k hk => hfl k (by omega)) hi' (by omega) hφ' fφ'
        (fun e he => by
          rcases pushNew_mem he with he | he
          · exact (pQ e he).below hb hc
          · exact (hQ e (List.mem_cons_of_mem _ he)).below hb hc)
        (fun x hx => (hA x hx).below hb hc) hI' hk' hres
  | f + 1, σ, φ, c, [], D, (v, k, t) :: A, E, φ', E', c', hr, hfl, hi, hf, hφ, fφ, hQ, hA, hI, hk,
      hres => by
      obtain ⟨ag, n₁, n₂, fr₁, fr₂⟩ := hA (v, k, t) List.mem_cons_self
      obtain ⟨φ₁, ps, c₁, hu, hc, σ', hb, hφ', fφ', hps, -⟩ :=
        unifyRowsB_complete hr.var hr.inj hφ fφ fr₁ fr₂ n₁ n₂ ag
      simp only [solveRowsB, hu] at hres
      obtain ⟨hI', hk'⟩ := unifyRowsB_bindInv hI hk fφ fr₁ fr₂ hu
      obtain ⟨hi', hm⟩ := hi.stepA hu
      obtain ⟨pQ, -⟩ := pairWork_ok hps
      exact solveRowsB_bindInv f σ' φ₁ c₁ _ _ A _ φ' E' c' (hr.below hb hfl)
        (fun k hk => hfl k (by omega)) hi' (by omega) hφ' fφ'
        (fun e he => by
          rcases pushNew_mem he with he | he
          · exact (pQ e he).below hb hc
          · simp at he)
        (fun x hx => (hA x (List.mem_cons_of_mem _ hx)).below hb hc) hI' hk' hres
  | f + 1, σ, φ, c, [], D, [], E, φ', E', c', _, _, _, _, _, _, _, _, hI, hk, hres => by
      simp only [solveRowsB, Option.some.injEq, Prod.mk.injEq] at hres
      obtain ⟨rfl, -, -⟩ := hres
      exact ⟨hI, hk⟩

/-- **The join's solver returns acyclic bindings of flexible rows** (on a sharing σ). -/
theorem solveRows_bindInv {flex : Nat → Bool} {σ : Subst2} {c : Nat} {Q : List (Row2 × Row2)}
    {A : List (Nat × List (Label × Sig2) × Option Nat)} {φ : RBind} {P : List (Sig2 × Sig2)}
    {c' : Nat} (hr : RigidOk flex σ) (hfl : ∀ k, c ≤ k → flex k = true)
    (hQ : ∀ e ∈ Q, EqOk σ c e) (hA : ∀ x ∈ A, ReqOk σ c x)
    (h : solveRows flex c Q A = some (φ, P, c')) :
    BindInv φ ∧ ∀ x ∈ φ, flex x.1 = true :=
  solveRowsB_bindInv _ σ [] c _ [] A [] φ P c' hr hfl (solverRows_inv Q A)
    (by simp [solveMeasure]) (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun e he => by
      rcases pushNew_mem he with he | he
      · exact hQ e he
      · simp at he)
    hA BindInv.nil (fun _ h => by simp at h) h

/-! ## `RBind.rows` reaches its fixpoint -/

section Rows

variable (flex : Nat → Bool) (φ : RBind)

/-- One round of `RBind.rows`. -/
def rowsStep (rs : List (Nat × Row2)) : List (Nat × Row2) :=
  φ.rows₀.map fun (v, r) => (v, r.subst (rowsSubst flex Ty.var rs))

/-- `n` rounds. -/
def rowsIt (n : Nat) : List (Nat × Row2) := (List.range n).foldl (fun rs _ => rowsStep flex φ rs) φ.rows₀

theorem rowsIt_succ (n : Nat) : rowsIt flex φ (n + 1) = rowsStep flex φ (rowsIt flex φ n) := by
  simp only [rowsIt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem RBind.rows_eq : φ.rows flex = rowsIt flex φ (φ.length + 1) := rfl

end Rows

theorem lookup_map_snd {α β γ : Type} [BEq α] [LawfulBEq α] (g : α → β → γ) :
    ∀ (l : List (α × β)) (v : α), (l.map fun x => (x.1, g x.1 x.2)).lookup v = (l.lookup v).map (g v)
  | [], _ => rfl
  | (k, b) :: l, v => by
      simp only [List.map_cons, List.lookup]
      by_cases e : v = k
      · subst e; simp
      · have : (v == k) = false := by simpa using e
        simp [this, lookup_map_snd g l v]

/-- The resolved binding of `v`. -/
def RBind.res₀ (φ : RBind) (v : Nat) : Row2 :=
  Row2.ofFlat (φ.resolve [] (some v)).1 (φ.resolve [] (some v)).2

theorem rows₀_lookup (φ : RBind) (v : Nat) :
    φ.rows₀.lookup v = (φ.lookup v).map fun _ => φ.res₀ v := by
  have : φ.rows₀ = φ.map fun x => (x.1, (fun u (_ : List (Label × Sig2) × Option Nat) => φ.res₀ u) x.1 x.2) := by
    simp only [RBind.rows₀, RBind.res₀]
  rw [this]
  exact lookup_map_snd (fun u (_ : List (Label × Sig2) × Option Nat) => φ.res₀ u) φ v

theorem rowsStep_lookup (flex : Nat → Bool) (φ : RBind) (rs : List (Nat × Row2)) (v : Nat) :
    (rowsStep flex φ rs).lookup v =
      (φ.lookup v).map fun _ => (φ.res₀ v).subst (rowsSubst flex Ty.var rs) := by
  have : rowsStep flex φ rs = φ.rows₀.map fun x =>
      (x.1, (fun _ (r : Row2) => r.subst (rowsSubst flex Ty.var rs)) x.1 x.2) := by
    simp only [rowsStep]
  rw [this, lookup_map_snd (fun _ (r : Row2) => r.subst (rowsSubst flex Ty.var rs)) φ.rows₀ v,
    rows₀_lookup, Option.map_map]
  rfl

theorem rowsIt_lookup_none {flex : Nat → Bool} {φ : RBind} {v : Nat} (h : φ.lookup v = none) :
    ∀ n, (rowsIt flex φ n).lookup v = none
  | 0 => by simp [rowsIt, rows₀_lookup, h]
  | n + 1 => by rw [rowsIt_succ, rowsStep_lookup, h]; rfl

/-- **Stabilisation.** Given a rank that drops along "occurs in the resolved binding" between
bound flexible rows, a row of rank below `n` is final after `n` rounds. -/
theorem rowsIt_stable {flex : Nat → Bool} {φ : RBind} (rank : Nat → Nat)
    (edge : ∀ v w, (φ.lookup v).isSome → w ∈ (φ.res₀ v).rowFv → flex w = true →
      (φ.lookup w).isSome → rank w < rank v) :
    ∀ n v, ((φ.lookup v).isSome → rank v < n) → ∀ m, n ≤ m →
      (rowsIt flex φ m).lookup v = (rowsIt flex φ n).lookup v := by
  intro n
  induction n with
  | zero =>
    intro v hv m _
    cases hl : φ.lookup v with
    | none => rw [rowsIt_lookup_none hl, rowsIt_lookup_none hl]
    | some _ => have := hv (by simp [hl]); omega
  | succ n ih =>
    intro v hv m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [rowsIt_succ, rowsIt_succ, rowsStep_lookup, rowsStep_lookup]
    cases hl : φ.lookup v with
    | none => rfl
    | some _ =>
      simp only [Option.map_some, Option.some.injEq]
      refine Row2.subst_ext_fv _ (fun _ _ => rfl) (fun w hw => ?_)
      simp only [rowsSubst]
      cases hf : flex w
      · rfl
      · simp only [ite_true]
        cases hlw : φ.lookup w with
        | none => rw [rowsIt_lookup_none hlw, rowsIt_lookup_none hlw]
        | some _ =>
          have hr := edge v w (by simp [hl]) hw hf (by simp [hlw])
          have hv' := hv (by simp [hl])
          rw [ih w (fun _ => by omega) m (by omega)]

/-- At the fixpoint, the solution satisfies the bindings: a bound flexible row is its resolved
binding under the solution. -/
theorem rows_fix {flex : Nat → Bool} {φ : RBind} (rank : Nat → Nat)
    (edge : ∀ v w, (φ.lookup v).isSome → w ∈ (φ.res₀ v).rowFv → flex w = true →
      (φ.lookup w).isSome → rank w < rank v)
    (hrank : ∀ v, (φ.lookup v).isSome → rank v ≤ φ.length) {v : Nat} (hv : flex v = true)
    (hl : (φ.lookup v).isSome) :
    (rowsSubst flex Ty.var (φ.rows flex)).row v =
      .nest ((φ.res₀ v).subst (rowsSubst flex Ty.var (φ.rows flex))) := by
  have st := rowsIt_stable rank edge (φ.length + 1) v (fun h => by have := hrank v h; omega)
    (φ.length + 2) (by omega)
  rw [rowsIt_succ, rowsStep_lookup] at st
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hl
  rw [hb, Option.map_some] at st
  simp only [rowsSubst, hv, ite_true, RBind.rows_eq, ← st]

/-! ## The ranking from a sharing σ -/

theorem Row2.rowFv_ofFlat {j : Nat} : ∀ {F : List (Label × Sig2)} {t : Option Nat},
    j ∈ (Row2.ofFlat F t).rowFv → (∃ p ∈ F, j ∈ p.2.rowFv) ∨ t = some j
  | [], none, h => by simp [Row2.ofFlat, Row2.rowFv] at h
  | [], some k, h => by
      simp only [Row2.ofFlat, Row2.rowFv, Tail2.rowFv, List.mem_singleton] at h
      exact .inr (by rw [h])
  | (l, s) :: F, t, h => by
      simp only [Row2.ofFlat, Row2.rowFv, List.mem_append] at h
      rcases h with h | h
      · exact .inl ⟨(l, s), List.mem_cons_self, h⟩
      · rcases Row2.rowFv_ofFlat h with ⟨p, hp, h⟩ | h
        · exact .inl ⟨p, List.mem_cons_of_mem _ hp, h⟩
        · exact .inr h

/-- A bound row occurring in a component of another's resolved binding is smaller under σ. -/
theorem sz_edge {σ : Subst2} {φ : RBind} (hI : BindInv φ) (hφ : Resp σ φ) {v w : Nat}
    (hv : (φ.lookup v).isSome) (hw : w ∈ (φ.res₀ v).rowFv) (hwb : (φ.lookup w).isSome) :
    (σ.row w).sz < (σ.row v).sz := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hv
  have nd : NdI σ ([], some v) := (hφ _ (mem_of_lookup_eq_some hb)).2.2
  obtain ⟨ag, -⟩ := resolve_agree hφ (a := ([], some v)) nd
  have unb := resolve_unb hI ([], some v)
  simp only [RBind.res₀] at hw
  generalize φ.resolve [] (some v) = R at ag unb hw
  obtain ⟨F, t⟩ := R
  rcases Row2.rowFv_ofFlat hw with ⟨p, hp, hpw⟩ | ht
  · have g := Sig2.sz_subst_ge σ p.2 w hpw
    obtain ⟨y, hy, ey⟩ := ag.symm.comp (mem_flatI_explicit (t := t) hp)
    rw [flatI_var] at hy
    have hm : (p.1, y.flatSort) ∈ (σ.row v).fsFields := by
      rw [Tail2.fsFields_eq]; exact mem_viewL.mpr ⟨y, hy, rfl⟩
    have := le_fieldsSz hm
    rw [Tail2.fsFields_sz] at this
    have e : y.sz = (p.2.subst σ).sz := by
      rw [← Sig2.sz_flatSort y, ey, Sig2.sz_flatSort]
    simp only at this
    rw [Sig2.sz_flatSort] at this
    omega
  · simp only at ht
    have := unb w ht
    rw [this] at hwb; cases hwb

theorem length_filter_mono {α : Type} {P Q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, P x → Q x) →
    (l.filter P).length ≤ (l.filter Q).length
  | [], _ => Nat.le_refl _
  | x :: l, h => by
      have := length_filter_mono (l := l) (fun a ha => h a (List.mem_cons_of_mem _ ha))
      simp only [List.filter_cons]
      cases hx : P x
      · cases Q x <;> simp <;> omega
      · simp [h x List.mem_cons_self hx]; omega

theorem length_filter_lt {α : Type} {P Q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, P x → Q x) →
    ∀ y ∈ l, Q y = true → P y = false → (l.filter P).length < (l.filter Q).length
  | [], _, _, hy, _, _ => by simp at hy
  | x :: l, h, y, hy, hq, hp => by
      have hl : (l.filter P).length ≤ (l.filter Q).length :=
        length_filter_mono (fun a ha => h a (List.mem_cons_of_mem _ ha))
      rcases List.mem_cons.mp hy with rfl | hy
      · simp only [List.filter_cons, hq, hp, ite_true]
        simp only [Bool.false_eq_true, ite_false, List.length_cons]
        omega
      · have := length_filter_lt (fun a ha => h a (List.mem_cons_of_mem _ ha)) y hy hq hp
        simp only [List.filter_cons]
        cases hx : P x
        · cases Q x <;> simp <;> omega
        · simp [h x List.mem_cons_self hx]; omega

/-- The rank of a row under σ: how many bound rows are smaller. -/
def szRank (σ : Subst2) (φ : RBind) (v : Nat) : Nat :=
  (φ.filter fun x => decide ((σ.row x.1).sz < (σ.row v).sz)).length

theorem szRank_edge {flex : Nat → Bool} {σ : Subst2} {φ : RBind} (hI : BindInv φ) (hφ : Resp σ φ) :
    ∀ v w, (φ.lookup v).isSome → w ∈ (φ.res₀ v).rowFv → flex w = true →
      (φ.lookup w).isSome → szRank σ φ w < szRank σ φ v := by
  intro v w hv hw _ hwb
  have lt := sz_edge hI hφ hv hw hwb
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hwb
  refine length_filter_lt (fun x _ h => ?_) (w, b) (mem_of_lookup_eq_some hb) ?_ ?_
  · simp only [decide_eq_true_eq] at h ⊢; omega
  · simpa using lt
  · simp

theorem szRank_le (σ : Subst2) (φ : RBind) (v : Nat) : szRank σ φ v ≤ φ.length :=
  List.length_filter_le _ _

/-- **The solution satisfies the bindings** (on acyclic bindings that a sharing σ respects): a
bound row is its resolved binding under the solution. -/
theorem rows_sat {flex : Nat → Bool} {σ : Subst2} {φ : RBind} (hI : BindInv φ) (hφ : Resp σ φ)
    {v : Nat} (hv : flex v = true) (hl : (φ.lookup v).isSome) :
    (rowsSubst flex Ty.var (φ.rows flex)).row v =
      .nest ((φ.res₀ v).subst (rowsSubst flex Ty.var (φ.rows flex))) :=
  rows_fix (szRank σ φ) (szRank_edge hI hφ) (fun v _ => szRank_le σ φ v) hv hl

/-! ## The solution satisfies the bindings exactly -/

theorem lookup_of_mem {β : Type} : ∀ {l : List (Nat × β)} {v : Nat} {b : β},
    (l.map Prod.fst).Nodup → (v, b) ∈ l → l.lookup v = some b
  | [], _, _, _, h => by simp at h
  | (k, c) :: l, v, b, hn, h => by
      simp only [List.map_cons, List.nodup_cons] at hn
      simp only [List.lookup]
      rcases List.mem_cons.mp h with e | h
      · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; simp
      · have hv : v ≠ k := fun e => hn.1 (e ▸ List.mem_map.mpr ⟨_, h, rfl⟩)
        have : (v == k) = false := by simpa using hv
        simp only [this]
        exact lookup_of_mem hn.2 h

theorem resolveR_prefix (φ : RBind) : ∀ (f : Nat) (fs gs : List (Label × Sig2)) (t : Option Nat),
    resolveR φ f (fs ++ gs) t = (fs ++ (resolveR φ f gs t).1, (resolveR φ f gs t).2)
  | 0, _, _, _ => rfl
  | _ + 1, _, _, none => rfl
  | f + 1, fs, gs, some v => by
      simp only [resolveR]
      split
      · rename_i fs' t' _
        rw [List.append_assoc]; exact resolveR_prefix φ f fs (gs ++ fs') t'
      · rfl

/-- Resolving a bound row: its binding's fields, then the resolution of its tail. -/
theorem resolve_unfold {φ : RBind} (hI : BindInv φ) {v : Nat} {fs : List (Label × Sig2)}
    {t : Option Nat} (hl : φ.lookup v = some (fs, t)) :
    φ.resolve [] (some v) = (fs ++ (φ.resolve [] t).1, (φ.resolve [] t).2) := by
  obtain ⟨i, hi, ei⟩ := lookup_index hl
  simp only [RBind.resolve, resolveR, hl, List.nil_append]
  cases t with
  | none => simp [resolveR_none]
  | some u =>
    have hu : ∀ j (hj : j < φ.length), φ[j].1 = u → j < i :=
      fun j hj e => hI.fwd i j hi hj u (by rw [ei]) e
    have := (resolveR_full hI i φ.length (φ.length + 1) [] u hu hi (by omega)).1
    rw [← List.append_nil fs, resolveR_prefix, List.append_nil, this]

section Sol

variable {flex : Nat → Bool} {σ : Subst2} {φ : RBind}

/-- The solution of the bindings (rows only). -/
abbrev sol (flex : Nat → Bool) (φ : RBind) : Subst2 := rowsSubst flex Ty.var (φ.rows flex)

theorem sol_unbound {u : Nat} (hu : φ.lookup u = none) : (sol flex φ).row u = .var u := by
  simp only [sol, rowsSubst, RBind.rows_eq, rowsIt_lookup_none hu]
  split <;> rfl

/-- Under the solution, a tail contributes the fields of its resolution, and ends in its
resolved tail. -/
theorem sol_tail (hI : BindInv φ) (hk : ∀ x ∈ φ, flex x.1 = true) (hφ : Resp σ φ)
    (t : Option Nat) :
    tailF (sol flex φ) t = (φ.resolve [] t).1.map (fun p => (p.1, p.2.subst (sol flex φ))) ∧
      tailI (sol flex φ) ([], t) = (φ.resolve [] t).2 := by
  cases t with
  | none => simp [tailF, tailI, RBind.resolve, resolveR_none]
  | some u =>
    cases hl : φ.lookup u with
    | none =>
      have e : φ.resolve [] (some u) = ([], some u) := by simp [RBind.resolve, resolveR, hl]
      simp [tailF, tailI, sol_unbound hl, e, Tail2.fields, Tail2.tailVar]
    | some b =>
      have hv : flex u = true := hk _ (mem_of_lookup_eq_some hl)
      have hs := rows_sat (flex := flex) hI hφ hv (by simp [hl])
      have unb := resolve_unb hI ([], some u)
      simp only [RBind.res₀] at hs
      simp only [tailF, tailI, Option.bind_some, sol, hs, Tail2.fields, Tail2.tailVar]
      generalize φ.resolve [] (some u) = R at unb ⊢
      obtain ⟨F, t'⟩ := R
      have ht : tailF (sol flex φ) t' = [] ∧ tailI (sol flex φ) ([], t') = t' := by
        cases t' with
        | none => simp [tailF, tailI]
        | some w =>
          have := sol_unbound (flex := flex) (unb w rfl)
          simp [tailF, tailI, this, Tail2.fields, Tail2.tailVar]
      obtain ⟨e₁, e₂⟩ := Row2.subst_flatI (sol flex φ) (Row2.ofFlat F t')
      rw [Row2.ofFlat_fields, Row2.ofFlat_tailVar] at e₁ e₂
      refine ⟨?_, ?_⟩
      · rw [e₁, flatI_eq, ht.1, List.append_nil]
      · rw [e₂]; exact ht.2

/-- **The solution satisfies every binding**, with equal flat views (exactly, not only up to
order). -/
theorem sol_binding (hI : BindInv φ) (hk : ∀ x ∈ φ, flex x.1 = true) (hφ : Resp σ φ)
    {x : Nat × List (Label × Sig2) × Option Nat} (hx : x ∈ φ) :
    flatI (sol flex φ) ([], some x.1) = flatI (sol flex φ) x.2 ∧
      tailI (sol flex φ) ([], some x.1) = tailI (sol flex φ) x.2 := by
  obtain ⟨v, fs, t⟩ := x
  have hl : φ.lookup v = some (fs, t) := lookup_of_mem hI.nodup hx
  obtain ⟨a₁, a₂⟩ := sol_tail (flex := flex) hI hk hφ (some v)
  obtain ⟨b₁, b₂⟩ := sol_tail (flex := flex) hI hk hφ t
  rw [resolve_unfold hI hl] at a₁ a₂
  refine ⟨?_, ?_⟩
  · show tailF (sol flex φ) (some v) = _
    rw [flatI_eq, a₁, b₁, List.map_append]
  · rw [a₂]
    simp only at b₂ ⊢
    rw [← b₂]
    cases t <;> rfl

end Sol

end RowModules
