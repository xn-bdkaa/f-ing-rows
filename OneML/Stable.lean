import OneML.WellFormed

/-!
# OneML: filling in keeps subtyping (theorem 4 of `docs/1ml.md`)

`Sub.subst`: if `Σ ≤ Σ'` with some variables unknown, then also once they are filled in, with anything valid:
small canonical constructors for type variables, plain rests without the forbidden labels for row variables.
-/

namespace OneML

/-! ## Substitutions that agree on a context

`λᾱ. β ᾱ` and `β` do the same to `β` with its arguments. -/

/-- A variable's image, with its arguments. -/
def Img.app : Img → STys → STy
  | .ren j, as => .var j as
  | .con c, as => c.body.gs (argG c.arity as)

theorem STy.subst_var (σ : Subst) (i : Nat) (as : STys) : (STy.var i as).subst σ = (σ.ty i).app (as.subst σ) := by
  simp only [STy.subst]; cases σ.ty i <;> rfl

/-- `σ` and `τ` do the same to every variable of `Γ` with its arguments, also when moved under binders. -/
def Subst.Same (Γ : KCtx) (σ τ : Subst) : Prop :=
  (∀ i n, Γ[i]? = some (.ty n) → ∀ (f : Nat → Nat) (as : STys), as.length = n →
    ((σ.ty i).rename f).app as = ((τ.ty i).rename f).app as) ∧
  ∀ i L, Γ[i]? = some (.row L) → σ.row i = τ.row i

theorem Subst.Same.lift {Γ : KCtx} {σ τ : Subst} (h : σ.Same Γ τ) (ks : List Kind) :
    (σ.lift ks.length).Same (ks ++ Γ) (τ.lift ks.length) := by
  constructor
  · intro i n hi f as ha
    simp only [Subst.lift]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true]
    · rw [List.getElem?_append_right (by omega)] at hi
      simp only [hlt, ite_false, Img.rename_rename]
      exact h.1 _ _ hi _ _ ha
  · intro i L hi
    simp only [Subst.lift]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true]
    · rw [List.getElem?_append_right (by omega)] at hi
      simp only [hlt, ite_false, h.2 _ _ hi]

theorem Con.rename_id (c : Con) : c.rename id = c := by
  simp only [Con.rename, STy.rename_ext (liftR_id c.arity), STy.rename_id]
theorem Img.rename_id (t : Img) : t.rename id = t := by
  cases t <;> simp only [Img.rename, Con.rename_id, id]

mutual
  theorem STy.subst_same : ∀ {Γ : KCtx} {σ τ : Subst} (s : STy), σ.Same Γ τ → s.WK Γ → s.subst σ = s.subst τ
    | _, σ, τ, .var i as, h, hs => by
        have := h.1 _ _ hs.1 id (as.subst τ) (STys.length_subst τ as)
        rw [Img.rename_id, Img.rename_id] at this
        rw [STy.subst_var, STy.subst_var, STys.subst_same as h hs.2.2, this]
    | _, _, _, .int, _, _ => rfl
    | _, _, _, .bool, _, _ => rfl
    | _, _, _, .typ x, h, hs => by simp only [STy.subst, ATy.subst_same x h hs]
    | _, _, _, .str r, h, hs => by simp only [STy.subst, Row.subst_same r h hs]
    | _, _, _, .fn ks s x, h, hs => by
        simp only [STy.subst, STy.subst_same s (h.lift ks) hs.1, ATy.subst_same x (h.lift ks) hs.2]
    | _, _, _, .mu n b as, h, hs => by
        simp only [STy.subst, STy.subst_same b (h.lift (muK n)) hs.1.2, STys.subst_same as h hs.2.2.2]
    | _, _, _, .sum r, h, hs => by simp only [STy.subst, Row.subst_same r h hs.2]
    | _, _, _, .pfn ks s x, h, hs => by
        simp only [STy.subst, STy.subst_same s (h.lift ks) hs.1, STy.subst_same x (h.lift ks) hs.2]
  theorem STys.subst_same : ∀ {Γ : KCtx} {σ τ : Subst} (s : STys), σ.Same Γ τ → s.WK Γ → s.subst σ = s.subst τ
    | _, _, _, .nil, _, _ => rfl
    | _, _, _, .cons a as, h, hs => by simp only [STys.subst, STy.subst_same a h hs.1, STys.subst_same as h hs.2]
  theorem ATy.subst_same : ∀ {Γ : KCtx} {σ τ : Subst} (s : ATy), σ.Same Γ τ → s.WK Γ → s.subst σ = s.subst τ
    | _, _, _, .ex ks s, h, hs => by simp only [ATy.subst, STy.subst_same s (h.lift ks) hs]
  theorem Row.subst_same : ∀ {Γ : KCtx} {σ τ : Subst} (s : Row), σ.Same Γ τ → s.WK Γ → s.subst σ = s.subst τ
    | _, _, _, .nil, _, _ => rfl
    | _, _, _, .cons _ s r, h, hs => by simp only [Row.subst, STy.subst_same s h hs.1, Row.subst_same r h hs.2]
    | _, _, _, .tail t, h, hs => by simp only [Row.subst, Tail.subst_same t h hs]
  theorem Tail.subst_same : ∀ {Γ : KCtx} {σ τ : Subst} (s : Tail), σ.Same Γ τ → s.WK Γ → s.subst σ = s.subst τ
    | _, _, _, .var j, h, ⟨L, hj⟩ => h.2 _ _ hj
    | _, _, _, .nest r, h, hs => by simp only [Tail.subst, Row.subst_same r h hs]
end

theorem Subst.lift_zero (σ : Subst) : (σ.lift 0).Eqv σ := by
  constructor <;> intro i <;> simp only [Subst.lift, Nat.not_lt_zero, ite_false, Nat.sub_zero]
  · exact Img.rename_id _
  · exact Tail.rename_id _

/-! ## Every variable chosen for itself -/

theorem varArgs_rename (f : Nat → Nat) : ∀ is : List Nat, (varArgs is).rename f = varArgs (is.map f)
  | [] => rfl
  | i :: is => by
      show STys.cons (.var (f i) .nil) ((varArgs is).rename f) = _
      rw [varArgs_rename f is]; rfl

theorem varArgs_canon : ∀ is : List Nat, (varArgs is).canon = varArgs is
  | [] => rfl
  | i :: is => by
      show STys.cons (.var i .nil) (varArgs is).canon = _
      rw [varArgs_canon is]; rfl

theorem varArgs_wf (Γ : KCtx) : ∀ is : List Nat, (varArgs is).WF Γ
  | [] => trivial
  | _ :: is => ⟨⟨rfl, trivial⟩, varArgs_wf Γ is⟩

theorem varArgs_gs {n : Nat} (bs : STys) : ∀ (as : STys) (k : Nat), k + as.length ≤ n →
    (∀ i, i < as.length → bs.get (k + i) = as.get i) →
    (varArgs (List.range' k as.length)).gs (argG n bs) = as
  | .nil, _, _, _ => rfl
  | .cons a as, k, hk, h => by
      simp only [STys.length] at hk h ⊢
      rw [List.range'_succ]
      show STys.cons ((STy.var k .nil).gs _) ((varArgs _).gs _) = _
      rw [varArgs_gs bs as (k + 1) (by omega) fun i hi => by
        have := h (i + 1) (by omega)
        rwa [show k + (i + 1) = k + 1 + i by omega] at this]
      have h0 : bs.get k = a := h 0 (by omega)
      simp only [STy.gs, argG, show k < n by omega, ite_true, h0]

theorem Con.eta_app (f : Nat → Nat) (i : Nat) (as : STys) :
    (Img.rename f (.con (Con.eta i as.length))).app as = .var (f i) as := by
  simp only [Con.eta, Img.rename, Con.rename, Img.app, STy.rename, liftR_add, varArgs_rename]
  rw [show (List.range as.length).map (liftR as.length f) = List.range as.length from
    (List.map_congr_left fun k hk => by simp [liftR, List.mem_range.mp hk]).trans (List.map_id _)]
  simp only [STy.gs, argG, show ¬ (f i + as.length < as.length) by omega, ite_false, Nat.add_sub_cancel]
  have := varArgs_gs (n := as.length) as as 0 (by omega) fun i _ => by rw [Nat.zero_add]
  rw [← List.range_eq_range'] at this
  exact congrArg _ this

theorem Con.eta_ok {Γ : KCtx} {i n : Nat} (h : Γ[i]? = some (.ty n)) : (Con.eta i n).WK Γ ∧ (Con.eta i n).WF Γ := by
  refine ⟨⟨varArgs_small _, ?_, varArgs_small _, varArgs_wk fun j hj => tyKinds_lt _ (List.mem_range.mp hj)⟩,
    ?_, varArgs_canon _, varArgs_wf _ _⟩
  · show (tyKinds n ++ Γ)[i + n]? = some (.ty (varArgs (List.range n)).length)
    rw [tyKinds_ge _ (by omega), Nat.add_sub_cancel, varArgs_length, List.length_range]; exact h
  · show STy.var _ (varArgs _).canon = _
    rw [varArgs_canon]; rfl

theorem Wits.self_valid (Γ : KCtx) (ks : List Kind) : (Wits.self ks).Valid (ks ++ Γ) ks := by
  intro i k hi
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  have hi' : (ks ++ Γ)[i]? = some k := by rw [List.getElem?_append_left hlt]; exact hi
  cases k with
  | ty n => simp only [Wits.self, hi]; exact ⟨rfl, Con.eta_ok hi'⟩
  | row L => exact Tail.var_fits hi'

theorem Wits.self_same (Γ : KCtx) (ks : List Kind) :
    ((Wits.self ks).inst ks.length ks.length).Same (ks ++ Γ) (.ren id) := by
  constructor
  · intro i n hi f as ha
    simp only [Wits.inst]
    by_cases hlt : i < ks.length
    · rw [List.getElem?_append_left hlt] at hi
      simp only [hlt, ite_true, Wits.self, hi]
      subst ha; exact Con.eta_app f i as
    · simp only [hlt, ite_false, show i - ks.length + ks.length = i by omega]; rfl
  · intro i L _
    simp only [Wits.inst]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true]; rfl
    · simp only [hlt, ite_false, show i - ks.length + ks.length = i by omega]; rfl

theorem STy.self_inst {Γ : KCtx} {ks : List Kind} {s : STy} (h : s.WK (ks ++ Γ)) :
    s.subst ((Wits.self ks).inst ks.length ks.length) = s := by
  rw [STy.subst_same s (Wits.self_same Γ ks) h, STy.subst_id]
theorem ATy.self_inst {Γ : KCtx} {ks : List Kind} {s : ATy} (h : s.WK (ks ++ Γ)) :
    s.subst ((Wits.self ks).inst ks.length ks.length) = s := by
  rw [ATy.subst_same s (Wits.self_same Γ ks) h, ATy.subst_id]

/-! ## Reflexivity -/

/-- Enough for `r ≤ r'`: `r` has every field of `r'`, and the same final variable if any. -/
theorem SubR.of_fields {Γ : KCtx} {r : Row} : ∀ (r' : Row),
    (∀ f ∈ r'.fields, (∃ p, r.access f.1 = some (p, f.2)) ∧ Sub Γ f.2 f.2) →
      (∀ j, r'.rest = some j → r.rest = some j) → SubR Γ r r'
  | .nil, _, _ => .nil
  | .cons l s r₂, h, ht => by
      obtain ⟨⟨p, hp⟩, hs⟩ := h (l, s) (List.mem_cons_self ..)
      exact .cons hp hs (SubR.of_fields r₂ (fun f hf => h f (List.mem_cons_of_mem _ hf)) ht)
  | .tail (.var j), _, ht => .rest (ht j rfl)
  | .tail (.nest r''), h, ht => .nest (SubR.of_fields r'' h ht)

/-- Enough for `⟨r⟩ ≤ ⟨r'⟩`: `r'` has every alternative of `r`. -/
theorem SubV.of_fields {Γ : KCtx} {r' : Row} : ∀ (r : Row), r.closed = true →
    (∀ f ∈ r.fields, (∃ p, r'.access f.1 = some (p, f.2)) ∧ Sub Γ f.2 f.2) → SubV Γ r r'
  | .nil, _, _ => .nil
  | .cons l s r₂, hc, h => by
      obtain ⟨⟨p, hp⟩, hs⟩ := h (l, s) (List.mem_cons_self ..)
      exact .cons hp hs (SubV.of_fields r₂ hc fun f hf => h f (List.mem_cons_of_mem _ hf))
  | .tail _, hc, _ => by cases hc

mutual
  /-- Every well-formed type is a subtype of itself. -/
  theorem Sub.refl : ∀ {Γ : KCtx} (s : STy), s.WK Γ → s.WF Γ → Sub Γ s s
    | _, .var _ _, _, _ => .var
    | _, .int, _, _ => .int
    | _, .bool, _, _ => .bool
    | _, .typ x, k, h => .typ (SubA.refl x k h) (SubA.refl x k h)
    | _, .str r, k, h => .str (.of_fields r
        (fun f hf => ⟨Row.access_of_mem h.1.1 h.1.2.1 hf, Row.refl_fields r k h.2 f hf⟩) (fun _ hj => hj))
    | Γ, .fn ks s x, k, h => by
        have h₁ := Sub.refl s k.1 h.1
        have h₂ := SubA.refl x k.2 h.2
        exact .fn (.self ks) (Wits.ok_iff.mpr (Wits.self_valid Γ ks)) (by rw [STy.self_inst k.1]; exact h₁)
          (by rw [ATy.self_inst k.2]; exact h₂)
    | _, .mu _ _ _, _, _ => .mu
    | _, .sum r, k, h => .sum (.of_fields r k.1
        (fun f hf => ⟨Row.access_of_mem h.1.1 h.1.2.1 hf, Row.refl_fields r k.2 h.2 f hf⟩))
    | Γ, .pfn ks s x, k, h => by
        have h₁ := Sub.refl s k.1 h.1
        have h₂ := Sub.refl x k.2 h.2
        exact .pfn (.self ks) (Wits.ok_iff.mpr (Wits.self_valid Γ ks)) (by rw [STy.self_inst k.1]; exact h₁)
          (by rw [STy.self_inst k.2]; exact h₂)
  theorem SubA.refl : ∀ {Γ : KCtx} (x : ATy), x.WK Γ → x.WF Γ → SubA Γ x x
    | Γ, .ex ks s, k, h => by
        have h₁ := Sub.refl s k h
        exact .ex (.self ks) (Wits.ok_iff.mpr (Wits.self_valid Γ ks)) (by rw [STy.self_inst k]; exact h₁)
  theorem Row.refl_fields : ∀ {Γ : KCtx} (r : Row), r.WK Γ → r.WF Γ → ∀ f ∈ r.fields, Sub Γ f.2 f.2
    | _, .nil, _, _, f, hf => by simp [Row.fields] at hf
    | _, .cons l s r, k, h, f, hf => by
        have h₁ := Sub.refl s k.1 h.1
        have h₂ := Row.refl_fields r k.2 h.2
        simp only [Row.fields, List.mem_cons] at hf
        rcases hf with rfl | hf
        · exact h₁
        · exact h₂ f hf
    | _, .tail t, k, h, f, hf => Tail.refl_fields t k h f hf
  theorem Tail.refl_fields : ∀ {Γ : KCtx} (t : Tail), t.WK Γ → t.WF Γ → ∀ f ∈ t.fields, Sub Γ f.2 f.2
    | _, .var _, _, _, f, hf => by simp [Tail.fields] at hf
    | _, .nest r, k, h, f, hf => Row.refl_fields r k h f hf
end

/-! ## Stability -/

mutual
  theorem Row.access_subst (σ : Subst) {l : Label} : ∀ {r : Row} {p : List Label} {s : STy},
      r.access l = some (p, s) → (r.subst σ).access l = some (p, s.subst σ)
    | .nil, _, _, h => by simp [Row.access] at h
    | .cons k s r, _, _, h => by
        simp only [Row.access, Row.subst] at h ⊢
        split at h
        · cases h
        · rename_i hk
          simp only [hk, ite_false]
          split at h
          · rename_i e; cases h; simp [e]
          · rename_i e; simp only [e, ite_false]; exact Row.access_subst σ h
    | .tail t, _, _, h => by
        have := Tail.access_subst σ (t := t) (by simpa [Row.access] using h)
        simpa [Row.access, Row.subst] using this
  theorem Tail.access_subst (σ : Subst) {l : Label} : ∀ {t : Tail} {p : List Label} {s : STy},
      t.access l = some (p, s) → (t.subst σ).access l = some (p, s.subst σ)
    | .var _, _, _, h => by simp [Tail.access] at h
    | .nest r, _, _, h => by
        simp only [Tail.access, Option.map_eq_some_iff] at h
        obtain ⟨⟨q, s'⟩, hq, h⟩ := h
        cases h
        simp [Tail.access, Tail.subst, Row.access_subst σ hq]
end

/-- A record ending in `ρ` has, once `ρ` is filled in, everything `ρ` stands for. -/
theorem SubR.filled {σ : Subst} {Γ Δ : KCtx} (hσ : σ.Valid Γ Δ) {r : Row} {j : Nat}
    (hr : (STy.str r).Fine Γ) (hj : r.rest = some j) : SubR Δ (r.subst σ) (.tail (σ.row j)) := by
  have hf := STy.Fine.subst hσ hr
  have hk : (r.subst σ).WK Δ := hf.1
  have hf' : (STy.str (r.subst σ)).WF Δ := hf.2
  refine .of_fields _ (fun f hm => ?_) (fun i hi => ?_)
  · have hm' : f ∈ (r.subst σ).fields := by
      rw [Row.subst_fields, hj]; exact List.mem_append_right _ hm
    exact ⟨Row.access_of_mem hf'.1.1 hf'.1.2.1 hm', Row.refl_fields _ hk hf'.2 f hm'⟩
  · rw [Row.subst_rest, hj]; exact hi

mutual
  theorem Sub.subst : ∀ {Γ Δ : KCtx} {σ : Subst} {s t : STy}, Sub Γ s t → σ.Valid Γ Δ → s.Fine Γ →
      t.Fine Γ → Sub Δ (s.subst σ) (t.subst σ)
    | _, _, _, _, _, .var, hσ, hs, _ => .refl _ (STy.Fine.subst hσ hs).1 (STy.Fine.subst hσ hs).2
    | _, _, _, _, _, .int, _, _, _ => .int
    | _, _, _, _, _, .bool, _, _, _ => .bool
    | _, _, _, _, _, .typ h₁ h₂, hσ, hs, ht => .typ (SubA.subst h₁ hσ hs ht) (SubA.subst h₂ hσ ht hs)
    | _, _, _, _, _, .str h, hσ, hs, ht => .str (SubR.subst h hσ hs ht.1 ht.2.2)
    | _, Δ, σ, _, _, .fn (ks := ks) (s := s) (x := x) (ks' := ks') w hw h₁ h₂, hσ, hs, ht => by
        have hσ' := hσ.lift ks'
        have hw := Wits.ok_iff.mp hw
        have k₁ := Sub.subst h₁ hσ' ⟨ht.1.1, ht.2.1⟩ (STy.Fine.subst (hw.inst ks') ⟨hs.1.1, hs.2.1⟩)
        have k₂ := SubA.subst h₂ hσ' (ATy.Fine.subst (hw.inst ks') ⟨hs.1.2, hs.2.2⟩) ⟨ht.1.2, ht.2.2⟩
        rw [STy.inst_subst] at k₁
        rw [ATy.inst_subst] at k₂
        exact .fn _ (Wits.ok_iff.mpr (hw.subst hσ')) k₁ k₂
    | _, _, _, _, _, .mu, hσ, hs, _ => .refl _ (STy.Fine.subst hσ hs).1 (STy.Fine.subst hσ hs).2
    | _, _, _, _, _, .sum h, hσ, hs, ht => .sum (SubV.subst h hσ hs.1.2 hs.2.2 ht.1.2 ht.2.2)
    | _, Δ, σ, _, _, .pfn (ks := ks) (s := s) (t := x) (ks' := ks') w hw h₁ h₂, hσ, hs, ht => by
        have hσ' := hσ.lift ks'
        have hw := Wits.ok_iff.mp hw
        have k₁ := Sub.subst h₁ hσ' ⟨ht.1.1, ht.2.1⟩ (STy.Fine.subst (hw.inst ks') ⟨hs.1.1, hs.2.1⟩)
        have k₂ := Sub.subst h₂ hσ' (STy.Fine.subst (hw.inst ks') ⟨hs.1.2, hs.2.2⟩) ⟨ht.1.2, ht.2.2⟩
        rw [STy.inst_subst] at k₁ k₂
        exact .pfn _ (Wits.ok_iff.mpr (hw.subst hσ')) k₁ k₂
    | _, Δ, σ, _, _, .pfnFn (ks := ks) (s := s) (t := x) (ks' := ks') w hw h₁ h₂, hσ, hs, ht => by
        have hσ' := hσ.lift ks'
        have hw := Wits.ok_iff.mp hw
        have f₂ := STy.Fine.subst (hw.inst ks') ⟨hs.1.2, hs.2.2⟩
        have k₁ := Sub.subst h₁ hσ' ⟨ht.1.1, ht.2.1⟩ (STy.Fine.subst (hw.inst ks') ⟨hs.1.1, hs.2.1⟩)
        have k₂ := SubA.subst h₂ hσ' (x := .ex [] _) f₂ ⟨ht.1.2, ht.2.2⟩
        rw [STy.inst_subst] at k₁
        simp only [ATy.subst, List.length_nil] at k₂
        rw [STy.subst_ext (Subst.lift_zero _), STy.inst_subst] at k₂
        exact .pfnFn _ (Wits.ok_iff.mpr (hw.subst hσ')) k₁ k₂
  theorem SubA.subst : ∀ {Γ Δ : KCtx} {σ : Subst} {x y : ATy}, SubA Γ x y → σ.Valid Γ Δ → x.Fine Γ →
      y.Fine Γ → SubA Δ (x.subst σ) (y.subst σ)
    | _, _, _, _, _, .ex (ks := ks) w hw h, hσ, hx, hy => by
        have hσ' := hσ.lift ks
        have hw := Wits.ok_iff.mp hw
        have k := Sub.subst h hσ' hx (STy.Fine.subst (hw.inst ks) hy)
        rw [STy.inst_subst] at k
        exact .ex _ (Wits.ok_iff.mpr (hw.subst hσ')) k
  theorem SubR.subst : ∀ {Γ Δ : KCtx} {σ : Subst} {r r' : Row}, SubR Γ r r' → σ.Valid Γ Δ →
      (STy.str r).Fine Γ → r'.WK Γ → r'.WF Γ → SubR Δ (r.subst σ) (r'.subst σ)
    | _, _, _, _, _, .nil, _, _, _, _ => .nil
    | _, _, σ, _, _, .cons hac h h', hσ, hr, hk, hw =>
        .cons (Row.access_subst σ hac)
          (Sub.subst h hσ ⟨Row.access_wk hr.1 hac, (Row.wf_iff _ _).mp hr.2.2 _ (Row.access_mem hac)⟩
            ⟨hk.1, hw.1⟩)
          (SubR.subst h' hσ hr hk.2 hw.2)
    | _, _, _, _, _, .rest hj, hσ, hr, _, _ => .filled hσ hr hj
    | _, _, _, _, _, .nest h, hσ, hr, hk, hw => .nest (SubR.subst h hσ hr hk hw)
  theorem SubV.subst : ∀ {Γ Δ : KCtx} {σ : Subst} {r r' : Row}, SubV Γ r r' → σ.Valid Γ Δ →
      r.WK Γ → r.WF Γ → r'.WK Γ → r'.WF Γ → SubV Δ (r.subst σ) (r'.subst σ)
    | _, _, _, _, _, .nil, _, _, _, _, _ => .nil
    | _, _, σ, _, _, .cons hac h h', hσ, hk, hw, hk', hw' =>
        .cons (Row.access_subst σ hac)
          (Sub.subst h hσ ⟨hk.1, hw.1⟩ ⟨Row.access_wk hk' hac, (Row.wf_iff _ _).mp hw' _ (Row.access_mem hac)⟩)
          (SubV.subst h' hσ hk.2 hw.2 hk' hw')
end

end OneML
