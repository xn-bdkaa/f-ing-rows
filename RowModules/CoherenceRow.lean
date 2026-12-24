import RowModules.CoherenceMono
import RowModules.InterpFct

/-!
# Coherence for row parameters (step 4 of `docs/levels.md`, 2026-12-23)

When a functor with row parameters is used at another functor signature, or a module is sealed with a
signature that hides rows, several rows may do. Here: **the choice cannot be observed**, for bodies without
binders. The rows may occur anywhere, also inside functors.
* `seal_coherent`: two ways of hiding rows give related packages.
* `fct_coherent`: two instances of a functor, each with its coercions, give related functors. The result
  is a plain signature here; abstract results are not covered.

A row parameter is read as the relation "converted from related records" (`RowR`): `rel_both` shows the
converted arguments related, and the converted results. The two are proved together, since inside a functor the
direction changes; `side` says that values related through two rows are values of the two instances. A field goes from the argument's
record into one row or the other, and on into the result, and `Conv.comp` with `Conv.coherent` say that the
way does not matter.

`coeT_fctInst`: the official coercion between two functors is one of those `fct_coherent` compares, for some
rows that fit. That these rows have no binders inside, as `RowsOk` asks, is not proved for the solver's
proposals (it holds for the exact remainder of an argument without binders, and for `midL`).
-/

namespace RowModules
open ETm
open Interp (MonoR)

/-! ## Paths into instances -/

/-- Access into the value of a tail. -/
def Tail2.acc (l : Label) : Tail2 → Option (List Label × Sig2)
  | .var _ => none
  | .nest r => r.access l
def Tail2.tacc : Tail2 → Option (List Label × Nat)
  | .var j => some ([], j)
  | .nest r => r.tailAccess

theorem getP_append : ∀ (p q : List Label) (v : ETm), v.getP (p ++ q) = (v.getP p).bind (·.getP q)
  | [], _, _ => rfl
  | l :: p, q, v => by
      simp only [List.cons_append, ETm.getP]
      cases v.get l with
      | none => rfl
      | some a => exact getP_append p q a

theorem get_val : ∀ {v : ETm} {l : Label} {a : ETm}, Ev v v → v.get l = some a → Ev a a
  | .rcons _ _ _, _, _, .rcons h₁ h₂, e => by
      simp only [ETm.get] at e; split at e
      · cases e; exact h₁
      · exact get_val h₂ e
  | .var _, _, _, _, e | .lit _, _, _, _, e | .lam _, _, _, _, e | .app _ _, _, _, _, e | .tlam _, _, _, _, e
  | .tapp _, _, _, _, e | .pack _, _, _, _, e | .unpack _ _, _, _, _, e | .rnil, _, _, _, e
  | .proj _ _, _, _, _, e => by simp [ETm.get] at e

theorem getP_val : ∀ (p : List Label) {v a : ETm}, Ev v v → v.getP p = some a → Ev a a
  | [], _, _, h, e => by simp only [ETm.getP, Option.some.injEq] at e; exact e ▸ h
  | _ :: p, _, _, h, e => by
      simp only [ETm.getP, Option.bind_eq_some_iff] at e
      obtain ⟨b, hb, e⟩ := e
      exact getP_val p (get_val h hb) e

section Paths
variable (σ : Subst2)

theorem access_named {l : Label} : ∀ {r : Row2} {p : List Label} {c : Sig2}, r.access l = some (p, c) →
    (r.subst σ).access l = some (p, c.subst σ)
  | .nil, _, _, h => by simp [Row2.access] at h
  | .cons k c' r, p, c, h => by
      simp only [Row2.access, Row2.subst] at h ⊢
      split at h
      · rename_i e; simp only [Option.some.injEq, Prod.mk.injEq] at h
        simp [e, h.1, h.2]
      · rename_i e
        split at h
        · cases h
        · rename_i e'; simp only [e, e', ite_false]; exact access_named h
  | .tail (.var _), _, _, h => by simp [Row2.access] at h
  | .tail (.nest r), _, _, h => by
      simp only [Row2.access, Row2.subst, Tail2.subst, Option.map_eq_some_iff] at h ⊢
      obtain ⟨⟨q, x⟩, h, e⟩ := h
      simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      exact ⟨_, access_named (r := r) h, rfl⟩

/-- A label that is not named in `r` is found in its tail. -/
theorem access_tail {l : Label} : ∀ {r : Row2}, l ∉ r.labels → tailLabel ∉ r.labels →
    (r.subst σ).access l = r.tailAccess.bind fun q => ((σ.row q.2).acc l).map fun e => (q.1 ++ e.1, e.2)
  | .nil, _, _ => rfl
  | .cons k c r, h, nt => by
      simp only [Row2.labels, Row2.fields, List.map_cons, List.mem_cons, not_or] at h nt
      simp only [Row2.subst, Row2.access, Row2.tailAccess, Ne.symm h.1, Ne.symm nt.1, ite_false]
      exact access_tail h.2 nt.2
  | .tail (.var j), _, _ => by
      simp only [Row2.subst, Tail2.subst, Row2.tailAccess, Option.bind_some]
      cases σ.row j with
      | var i => rfl
      | nest r => simp only [Row2.access, Tail2.acc]; cases r.access l <;> rfl
  | .tail (.nest r), h, nt => by
      simp only [Row2.subst, Tail2.subst, Row2.access, Row2.tailAccess]
      rw [access_tail (r := r) h nt]
      cases r.tailAccess with
      | none => rfl
      | some q =>
        simp only [Option.bind_some, Option.map_some]
        cases (σ.row q.2).acc l <;> rfl

theorem tailAccess_sub : ∀ {r : Row2}, tailLabel ∉ r.labels →
    (r.subst σ).tailAccess = r.tailAccess.bind fun q => (σ.row q.2).tacc.map fun e => (q.1 ++ e.1, e.2)
  | .nil, _ => rfl
  | .cons k c r, nt => by
      simp only [Row2.labels, Row2.fields, List.map_cons, List.mem_cons, not_or] at nt
      simp only [Row2.subst, Row2.tailAccess, Ne.symm nt.1, ite_false]
      exact tailAccess_sub nt.2
  | .tail (.var j), _ => by
      simp only [Row2.subst, Tail2.subst, Row2.tailAccess, Option.bind_some]
      cases σ.row j with
      | var i => rfl
      | nest r => simp only [Row2.tailAccess, Tail2.tacc]; cases r.tailAccess <;> rfl
  | .tail (.nest r), nt => by
      simp only [Row2.subst, Tail2.subst, Row2.tailAccess]
      rw [tailAccess_sub (r := r) nt]
      cases r.tailAccess with
      | none => rfl
      | some q =>
        simp only [Option.bind_some, Option.map_some]
        cases (σ.row q.2).tacc <;> rfl

theorem Shape_sub : ∀ {r : Row2} {w : ETm}, (r.subst σ).Shape w → r.Shape w
  | .nil, _, h => h
  | .cons _ _ r, _, ⟨a, w, e, h⟩ => ⟨a, w, e, Shape_sub (r := r) h⟩
  | .tail (.var j), w, h => by
      simp only [Row2.subst, Tail2.subst] at h
      cases hj : σ.row j with
      | var i => rw [hj] at h; exact h
      | nest r => rw [hj] at h; obtain ⟨a, e, -⟩ := h; exact ⟨a, e⟩
  | .tail (.nest r), _, ⟨a, e, h⟩ => ⟨a, e, Shape_sub (r := r) h⟩

end Paths

/-- A record of the shape of `r` has a value at its tail. -/
theorem shape_tail : ∀ {r : Row2} {w : ETm} {p : List Label} {j : Nat}, r.Shape w → tailLabel ∉ r.labels →
    r.tailAccess = some (p, j) → ∃ a, w.getP p = some a
  | .nil, _, _, _, _, _, h => by simp [Row2.tailAccess] at h
  | .cons l _ r, _, p, j, ⟨a, w, e, h⟩, nt, hj => by
      subst e
      simp only [Row2.labels, Row2.fields, List.map_cons, List.mem_cons, not_or] at nt
      simp only [Row2.tailAccess, Ne.symm nt.1, ite_false] at hj
      obtain ⟨b, hb⟩ := shape_tail h nt.2 hj
      obtain ⟨p', rfl⟩ := Row2.tailAccess_shape hj
      exact ⟨b, by simpa [ETm.getP, ETm.get, nt.1] using hb⟩
  | .tail (.var _), _, _, _, ⟨a, e⟩, _, hj => by
      subst e
      simp only [Row2.tailAccess, Option.some.injEq, Prod.mk.injEq] at hj
      exact ⟨a, by simp [← hj.1, ETm.getP, ETm.get]⟩
  | .tail (.nest r), _, _, _, ⟨a, e, h⟩, nt, hj => by
      subst e
      simp only [Row2.tailAccess, Option.map_eq_some_iff] at hj
      obtain ⟨⟨q, i⟩, hj, e⟩ := hj
      simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      obtain ⟨b, hb⟩ := shape_tail (r := r) h nt hj
      exact ⟨b, by simpa [ETm.getP, ETm.get] using hb⟩

/-- The value has the record structure of the row, if it is one. -/
def Tail2.Shape : Tail2 → ETm → Prop
  | .var _, _ => True
  | .nest r, u => r.Shape u

theorem shape_at_tail (σ : Subst2) : ∀ {r : Row2} {w u : ETm} {p : List Label} {j : Nat},
    (r.subst σ).Shape w → tailLabel ∉ r.labels → r.tailAccess = some (p, j) → w.getP p = some u →
    (σ.row j).Shape u
  | .nil, _, _, _, _, _, _, h, _ => by simp [Row2.tailAccess] at h
  | .cons l _ r, _, u, p, j, ⟨a, w, e, h⟩, nt, hj, hu => by
      subst e
      simp only [Row2.labels, Row2.fields, List.map_cons, List.mem_cons, not_or] at nt
      simp only [Row2.tailAccess, Ne.symm nt.1, ite_false] at hj
      obtain ⟨p', rfl⟩ := Row2.tailAccess_shape hj
      exact shape_at_tail σ (r := r) h nt.2 hj (by simpa [ETm.getP, ETm.get, nt.1] using hu)
  | .tail (.var i), w, u, _, j, h, _, hj, hu => by
      simp only [Row2.tailAccess, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      simp only [Row2.subst, Tail2.subst] at h
      cases hσ : σ.row i with
      | var _ => trivial
      | nest r =>
        rw [hσ] at h
        obtain ⟨a, e, h⟩ := h
        subst e
        simp only [ETm.getP, ETm.get, ite_true, Option.bind_some, Option.some.injEq] at hu
        subst hu; exact h
  | .tail (.nest r), _, u, _, _, ⟨a, e, h⟩, nt, hj, hu => by
      subst e
      simp only [Row2.tailAccess, Option.map_eq_some_iff] at hj
      obtain ⟨⟨q, i⟩, hj, e⟩ := hj
      simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      exact shape_at_tail σ (r := r) h nt hj (by simpa [ETm.getP, ETm.get] using hu)

theorem V_getP_unique {v a b : ETm} {p : List Label} (h : v.getP p = some a) (h' : v.getP p = some b) :
    a = b := by rw [h] at h'; exact Option.some.inj h'

/-! ## The reading of a row parameter -/

/-- `u` is a value of the row `w`, its fields converted from those of the record `a` of signature `rA`. -/
def FromRec (rA : Row2) (w : Tail2) (a u : ETm) : Prop :=
  (∀ l p W, w.acc l = some (p, W) → ∃ pA A x b h, rA.access l = some (pA, A) ∧ Conv A W h ∧ Tot A h ∧
    a.getP pA = some x ∧ u.getP p = some b ∧ h x b) ∧
  ∀ p π, w.tacc = some (p, π) → ∃ pA x, rA.tailAccess = some (pA, π) ∧ a.getP pA = some x ∧
    u.getP p = some x

/-- Values of two rows, converted from related records. -/
def RowR (β : String → VRel) (ρ : REnv) (Δ : Ctx2) (w₁ w₂ : Tail2) : VRel := fun u u' =>
  (Ev u u ∧ w₁.Shape u) ∧ (Ev u' u' ∧ w₂.Shape u') ∧ ∃ rA a a', (Sig2.str rA).WF Δ ∧ (Sig2.str rA).tr.V β ρ a a' ∧
    FromRec rA w₁ a u ∧ FromRec rA w₂ a' u'

/-- The readings of the parameters `ks`, instantiated at types `ts` and at rows `rs₁`, `rs₂`. -/
def parR (β : String → VRel) (ρ : REnv) (Δ : Ctx2) (ks : List Kind2) (ts : Nat → Ty)
    (rs₁ rs₂ : Nat → Tail2) : REnv := fun i => match ks[i]? with
  | some (.row _) => RowR β ρ Δ (rs₁ i) (rs₂ i)
  | _ => (ts i).toF.V β ρ

theorem parR_vals {β : String → VRel} (hβ : ∀ b, (β b).Vals) {ρ : REnv} (hρ : ρ.Vals) {Δ : Ctx2}
    {ks : List Kind2} {ts : Nat → Ty} {rs₁ rs₂ : Nat → Tail2} : (parR β ρ Δ ks ts rs₁ rs₂).Vals := by
  intro i
  show VRel.Vals (parR β ρ Δ ks ts rs₁ rs₂ i)
  unfold parR
  split
  · exact fun v w h => ⟨h.1.1, h.2.1.1⟩
  · exact fun v w h => V_vals hβ _ hρ h

section Main
variable {β : String → VRel} {Γ : Ctx2} {ks ks' : List Kind2} {ts : Nat → Ty} {rs₁ rs₂ : Nat → Tail2}
  {ρ R' : REnv}

/-- Without row parameters inside, an instance is read as the signature itself. -/
theorem V_closed {t : Sig2} (tk : t.WK (ks ++ Γ)) (hf : ∀ j ∈ t.rowFv, ks.length ≤ j) (rs : Nat → Tail2) :
    t.tr.V β (REnv.ext ks.length (parR β (REnv.ext ks'.length R' ρ) (ks' ++ Γ) ks ts rs₁ rs₂) ρ) =
      (t.subst (Subst2.inst ks.length ks'.length ts rs)).tr.V β (REnv.ext ks'.length R' ρ) := by
  -- the readings of the row parameters do not matter
  let κ : Subst2 := ⟨Ty.var, fun i => if i < ks.length then .nest .nil else .var i⟩
  have hκ : t.subst κ = t := by
    conv => rhs; rw [← Sig2.subst_id t]
    exact Sig2.subst_ext_fv t (fun _ _ => rfl) fun j hj => by
      simp only [κ, Subst2.id, show ¬ j < ks.length from Nat.not_lt.mpr (hf j hj), ite_false]
  have drop : ∀ {ρ₁ ρ₂ : REnv}, (∀ i, (∀ L, (ks ++ Γ)[i]? = some (.row L) → ¬ i < ks.length) → ρ₁ i = ρ₂ i) →
      t.tr.V β ρ₁ = t.tr.V β ρ₂ := by
    intro ρ₁ ρ₂ h
    have e := Sig2.tr_subst κ t tk
    rw [hκ] at e
    rw [e, V_subst, V_subst]
    congr 1
    funext i
    simp only [Subst2.toF, κ]
    split
    · rename_i L hL
      by_cases hi : i < ks.length
      · simp only [hi, ite_true]; rfl
      · simp only [hi, ite_false]; exact h i fun _ _ => hi
    · rename_i hn
      exact h i fun L hL => absurd hL (hn L)
  rw [inst_rows_out (rs' := Interp.nilRows) hf, Sig2.tr_subst _ t tk, V_subst]
  refine (drop (ρ₂ := fun i => ((Subst2.inst ks.length ks'.length ts Interp.nilRows).toF (ks ++ Γ) i).V β
    (REnv.ext ks'.length R' ρ)) fun i hi => ?_)
  simp only [REnv.ext, Subst2.toF, Subst2.inst]
  by_cases h : i < ks.length
  · simp only [h, ite_true, parR, List.getElem?_append_left h]
    split
    · rename_i L hL
      exact absurd h (hi L (by rw [List.getElem?_append_left h]; exact hL))
    · split
      · rename_i hn _ L hL; exact absurd hL (hn L)
      · rfl
  · simp only [h, ite_false]
    have e : (fun v w => ρ (i - ks.length) v w) =
        (FTy.var (i - ks.length + ks'.length)).V β (REnv.ext ks'.length R' ρ) := by
      funext v w
      simp only [FTy.V, REnv.ext, show ¬ i - ks.length + ks'.length < ks'.length by omega, ite_false,
        Nat.add_sub_cancel]
    split
    · simp only [Tail2.tr]; exact e
    · simp only [Ty.toF]; exact e

theorem parR_row {j : Nat} (hj : j < ks.length) {L : RowK} (hk : ks[j] = .row L) {ρ' : REnv} {Δ : Ctx2} :
    parR β ρ' Δ ks ts rs₁ rs₂ j = RowR β ρ' Δ (rs₁ j) (rs₂ j) := by
  simp only [parR, List.getElem?_eq_getElem hj, hk]

/-- A parameter that is a record tail is a row. -/
theorem tail_isRow {r : Row2} (w : (Sig2.str r).WF (ks ++ Γ)) {j : Nat} (h : r.tailVar = some j)
    (hj : j < ks.length) : ∃ L, ks[j] = .row L := by
  obtain ⟨L, hL, -⟩ := w.2.1 j h
  rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, Option.some.injEq] at hL
  exact ⟨L, hL⟩

theorem rigid_env {j : Nat} (hj : ¬ j < ks.length) (R : REnv) :
    REnv.ext ks.length R ρ j = REnv.ext ks'.length R' ρ (j - ks.length + ks'.length) := by
  simp only [REnv.ext, hj, ite_false, show ¬ j - ks.length + ks'.length < ks'.length by omega,
    Nat.add_sub_cancel]

/-- One side of the row at a tail: the converted record's tail comes from the source record. -/
theorem fromRec_of {Δ : Ctx2} {rA r : Row2} {σ : Subst2} {gl : Label → Fn} {cs : Label → Sig2} {j : Nat}
    {p : List Label} (wA : (Sig2.str rA).WF Δ) (wr : (Sig2.str (r.subst σ)).WF Δ) (nt : tailLabel ∉ r.labels)
    (hl : ∀ q ∈ (r.subst σ).fields, rA.lookup q.1 = some (cs q.1))
    (hc : ∀ q ∈ (r.subst σ).fields, Conv (cs q.1) q.2 (gl q.1))
    (ht : ∀ q ∈ (r.subst σ).fields, Tot (cs q.1) (gl q.1)) (tl : rA.TailLe (r.subst σ))
    (hj : r.tailAccess = some (p, j)) {a b u : ETm} (ia : Inh (.str rA) a)
    (hb : RecRel rA (r.subst σ) gl a b) (hu : b.getP p = some u) : FromRec rA (σ.row j) a u := by
  obtain ⟨-, fl, tf⟩ := hb
  refine ⟨fun l q W hW => ?_, fun q π hπ => ?_⟩
  · have hn : l ∉ r.labels := fun hin => by
      have nd := wr.1.1
      rw [Row2.subst_labels, Row2.tailAccess_tailVar hj] at nd
      have hm : (l, W) ∈ (σ.row j).fields := by
        cases hσ : σ.row j with
        | var i => rw [hσ] at hW; simp [Tail2.acc] at hW
        | nest s => rw [hσ] at hW; exact Row2.access_mem (r := s) hW
      exact (List.nodup_append.mp nd).2.2 l hin l (List.mem_map.mpr ⟨_, hm, rfl⟩) rfl
    have hac : (r.subst σ).access l = some (p ++ q, W) := by
      rw [access_tail σ hn nt, hj]; simp [hW]
    have hm := Row2.access_mem hac
    obtain ⟨pA, hA⟩ := Row2.access_of_lookup rA wA.1.2 (hl _ hm)
    obtain ⟨x, hx, _⟩ := inh_path ia hA
    obtain ⟨y, hy, k⟩ := fl _ _ _ _ _ _ hA hac hx
    rw [getP_append, hu, Option.bind_some] at hy
    exact ⟨pA, _, x, y, _, hA, hc _ hm, ht _ hm, hx, hy, k⟩
  · have hac : (r.subst σ).tailAccess = some (p ++ q, π) := by
      rw [tailAccess_sub σ nt, hj]; simp [hπ]
    rcases tl with e | e
    · rw [Row2.tailAccess_tailVar hac] at e; cases e
    · obtain ⟨pA, hA⟩ := Row2.tailAccess_of_tailVar rA wA.1.2 (e.symm.trans (Row2.tailAccess_tailVar hac))
      obtain ⟨x, hx⟩ := inh_tail ia hA
      have := tf _ _ _ _ hA hac hx
      rw [getP_append, hu, Option.bind_some] at this
      exact ⟨pA, x, hA, hx, this⟩

/-- What `RowR` says of one side: `u` is a value of the row `w`. -/
def RowInh (w : Tail2) (u : ETm) : Prop := w.Shape u ∧ (∀ l p W, w.acc l = some (p, W) → ∃ b, u.getP p = some b ∧ Inh W b) ∧
  ∀ p π, w.tacc = some (p, π) → ∃ x, u.getP p = some x

theorem FromRec.inh (hβ : ∀ b, (β b).Vals) {ρ' : REnv} (hρ' : ρ'.Vals) {Δ : Ctx2} {rA : Row2} (wA : (Sig2.str rA).WF Δ) {w : Tail2} (wf : w.WF Δ) {a u : ETm}
    (ia : Inh (.str rA) a) (sh : w.Shape u) (h : FromRec rA w a u) : RowInh w u := by
  refine ⟨sh, fun l p W hW => ?_, fun p π hπ => ?_⟩
  · obtain ⟨pA, A, x, b, g, hA, hC, hT, hx, hb, k⟩ := h.1 l p W hW
    obtain ⟨x', hx', ix⟩ := inh_path ia hA
    rw [hx] at hx'; cases hx'
    have wW : W.WF Δ := by
      cases w with
      | var _ => simp [Tail2.acc] at hW
      | nest s => exact Row2.WF_of_fields (r := s) wf _ (Row2.access_mem hW)
    exact ⟨b, hb, hC.inh hT (Row2.WF_of_fields wA.2.2 _ (Row2.access_mem hA)) wW ix k⟩
  · obtain ⟨pA, x, _, _, hx⟩ := h.2 p π hπ; exact ⟨x, hx⟩

theorem shape_subst {σ : Subst2} : ∀ {r : Row2} {w : ETm}, r.Shape w → tailLabel ∉ r.labels →
    (∀ p j, r.tailAccess = some (p, j) → ∀ u, w.getP p = some u → (σ.row j).Shape u) → (r.subst σ).Shape w
  | .nil, _, h, _, _ => h
  | .cons l _ r, _, ⟨a, w, e, h⟩, nt, ht => by
      subst e
      simp only [Row2.labels, Row2.fields, List.map_cons, List.mem_cons, not_or] at nt
      refine ⟨a, w, rfl, shape_subst (r := r) h nt.2 fun p j hj u hu => ?_⟩
      obtain ⟨p', rfl⟩ := Row2.tailAccess_shape hj
      exact ht _ j (by simp only [Row2.tailAccess, Ne.symm nt.1, ite_false]; exact hj) u
        (by simpa [ETm.getP, ETm.get, nt.1] using hu)
  | .tail (.var j), _, ⟨a, e⟩, _, ht => by
      subst e
      have := ht [tailLabel] j rfl a (by simp [ETm.getP, ETm.get])
      simp only [Row2.subst, Tail2.subst]
      cases hσ : σ.row j with
      | var _ => exact ⟨a, rfl⟩
      | nest s => rw [hσ] at this; exact ⟨a, rfl, this⟩
  | .tail (.nest r), _, ⟨a, e, h⟩, nt, ht => by
      subst e
      refine ⟨a, rfl, shape_subst (r := r) h nt fun p j hj u hu => ?_⟩
      exact ht (tailLabel :: p) j (by simp [Row2.tailAccess, hj]) u (by simpa [ETm.getP, ETm.get] using hu)

/-- **One side at a time.** Values related at `t` through two choices of rows are values of the two instances. -/
theorem side (hβ : ∀ b, (β b).Vals) (hρ : ρ.Vals) (hR' : R'.Vals)
    (wr₁ : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs₁ i).WF (ks' ++ Γ))
    (wr₂ : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs₂ i).WF (ks' ++ Γ)) {t : Sig2} (mt : MonoR t) :
    t.WF (ks ++ Γ) → ∀ {q q' : ETm}, t.tr.V β (REnv.ext ks.length
      (parR β (REnv.ext ks'.length R' ρ) (ks' ++ Γ) ks ts rs₁ rs₂) ρ) q q' →
    Inh (t.subst (Subst2.inst ks.length ks'.length ts rs₁)) q ∧
      Inh (t.subst (Subst2.inst ks.length ks'.length ts rs₂)) q' := by
  have hρ' : (REnv.ext ks'.length R' ρ).Vals := hR'.ext hρ
  have hv : (REnv.ext ks.length (parR β (REnv.ext ks'.length R' ρ) (ks' ++ Γ) ks ts rs₁ rs₂) ρ).Vals :=
    (parR_vals hβ hρ').ext hρ
  induction mt with
  | val => intro _ q q' h; have := V_vals hβ _ hv h
           exact ⟨.leaf (fun _ e => by cases e) (fun _ _ e => by cases e) this.1,
             .leaf (fun _ e => by cases e) (fun _ _ e => by cases e) this.2⟩
  | typ => intro _ q q' h; have := V_vals hβ _ hv h
           exact ⟨.leaf (fun _ e => by cases e) (fun _ _ e => by cases e) this.1,
             .leaf (fun _ e => by cases e) (fun _ _ e => by cases e) this.2⟩
  | rcomp => intro _ q q' h; have := V_vals hβ _ hv h
             exact ⟨.leaf (fun _ e => by cases e) (fun _ _ e => by cases e) this.1,
               .leaf (fun _ e => by cases e) (fun _ _ e => by cases e) this.2⟩
  | fct => intro _ q q' h; have := V_vals hβ _ hv h
           have i := V_fct.mp h
           exact ⟨.leaf (fun _ e => by cases e) (fun _ _ _ => i.1) this.1,
             .leaf (fun _ e => by cases e) (fun _ _ _ => i.2.1) this.2⟩
  | @str r nr _ ih =>
    intro tw q q' h
    obtain ⟨sh, sh'⟩ := V_shape r h
    have vals := V_vals hβ _ hv h
    -- the values of the row
    have row : ∀ {p j}, r.tailAccess = some (p, j) → ∃ u u', q.getP p = some u ∧ q'.getP p = some u' ∧
        RowInh ((Subst2.inst ks.length ks'.length ts rs₁).row j) u ∧
        RowInh ((Subst2.inst ks.length ks'.length ts rs₂).row j) u' := fun {p j} hj => by
      obtain ⟨u, u', hu, hu', hV⟩ := V_path p (Row2.tailAccess_tr hj) h
      refine ⟨u, u', hu, hu', ?_⟩
      by_cases hjk : j < ks.length
      · obtain ⟨L, hL⟩ := tail_isRow tw (Row2.tailAccess_tailVar hj) hjk
        simp only [FTy.V, REnv.ext, hjk, ite_true, parR_row hjk hL] at hV
        obtain ⟨⟨-, s₁⟩, ⟨-, s₂⟩, rA, a, a', wA, hA, f₁, f₂⟩ := hV
        simp only [Subst2.inst, hjk, ite_true]
        exact ⟨f₁.inh hβ hρ' wA (wr₁ j hjk L hL) (Inh.l hβ hρ' hA) s₁,
          f₂.inh hβ hρ' wA (wr₂ j hjk L hL) (Inh.r hβ hρ' hA) s₂⟩
      · simp only [Subst2.inst, hjk, ite_false]
        refine ⟨⟨trivial, fun l p W h => by simp [Tail2.acc] at h, fun p π h => ?_⟩,
          ⟨trivial, fun l p W h => by simp [Tail2.acc] at h, fun p π h => ?_⟩⟩ <;>
        · simp only [Tail2.tacc, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]; exact ⟨_, rfl⟩
    -- one side
    have one : ∀ (rs : Nat → Tail2) (v : ETm), Ev v v → r.Shape v →
        (∀ {p j}, r.tailAccess = some (p, j) → ∃ u, v.getP p = some u ∧
          RowInh ((Subst2.inst ks.length ks'.length ts rs).row j) u) →
        (∀ {l p c}, r.access l = some (p, c) → ∃ x, v.getP p = some x ∧
          Inh (c.subst (Subst2.inst ks.length ks'.length ts rs)) x) →
        Inh ((Sig2.str r).subst (Subst2.inst ks.length ks'.length ts rs)) v := by
      intro rs v ev shv hrow hfld
      have acc : ∀ l p c, (r.subst (Subst2.inst ks.length ks'.length ts rs)).access l = some (p, c) →
          ∃ x, v.getP p = some x ∧ Inh c x := fun l p c hac => by
        by_cases hin : l ∈ r.labels
        · obtain ⟨⟨l', c₀⟩, hlc, el⟩ := List.mem_map.mp hin
          simp only at el; subst el
          obtain ⟨p₀, hp₀⟩ := Row2.access_of_lookup r tw.1.2 (Row2.lookup_of_mem nr hlc)
          rw [access_named _ hp₀] at hac; cases hac
          exact hfld hp₀
        · rw [access_tail _ hin tw.1.2, Option.bind_eq_some_iff] at hac
          obtain ⟨⟨p₀, j⟩, hj, hac⟩ := hac
          obtain ⟨⟨i, X⟩, d, e⟩ := Option.map_eq_some_iff.mp hac
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          obtain ⟨u, hu, hR⟩ := hrow hj
          obtain ⟨b, hb, ib⟩ := hR.2.1 _ _ _ d
          exact ⟨b, by rw [getP_append, hu]; exact hb, ib⟩
      refine .str (r := r.subst _) ev (shape_subst shv tw.1.2 fun p j hj u hu => ?_) (fun l p c hac => ?_)
        (fun l p c a hac ha => ?_) fun p π hπ => ?_
      · obtain ⟨u', hu', hR⟩ := hrow hj
        rw [hu] at hu'; cases hu'; exact hR.1
      · obtain ⟨x, hx, -⟩ := acc l p c hac; exact ⟨x, hx⟩
      · obtain ⟨x, hx, ix⟩ := acc l p c hac; rw [ha] at hx; cases hx; exact ix
      · rw [tailAccess_sub _ tw.1.2, Option.bind_eq_some_iff] at hπ
        obtain ⟨⟨p₀, j⟩, hj, hπ⟩ := hπ
        obtain ⟨⟨i, π'⟩, d, e⟩ := Option.map_eq_some_iff.mp hπ
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨u, hu, hR⟩ := hrow hj
        obtain ⟨x, hx⟩ := hR.2.2 _ _ d
        exact ⟨x, by rw [getP_append, hu]; exact hx⟩
    refine ⟨one rs₁ q vals.1 sh (fun hj => ?_) (fun hac => ?_), one rs₂ q' vals.2 sh' (fun hj => ?_) fun hac => ?_⟩
    · obtain ⟨u, _, hu, -, h, -⟩ := row hj; exact ⟨u, hu, h⟩
    · obtain ⟨x, x', hx, -, hV⟩ := V_path _ (Row2.access_tr hac) h
      have hm := Row2.access_mem hac
      exact ⟨x, hx, (ih _ hm (Row2.WF_of_fields tw.2.2 _ hm) hV).1⟩
    · obtain ⟨_, u, -, hu, -, h⟩ := row hj; exact ⟨u, hu, h⟩
    · obtain ⟨x, x', -, hx, hV⟩ := V_path _ (Row2.access_tr hac) h
      have hm := Row2.access_mem hac
      exact ⟨x', hx, (ih _ hm (Row2.WF_of_fields tw.2.2 _ hm) hV).2⟩

theorem fct_inst (n m : Nat) (rs : Nat → Tail2) (s x : Sig2) :
    (Sig2.fct [] s (.ex [] x)).subst (Subst2.inst n m ts rs) =
      .fct [] (s.subst (Subst2.inst n m ts rs)) (.ex [] (x.subst (Subst2.inst n m ts rs))) := fct_subst0 _ _ _

/-- **Into the parameters, and out of them.** Two conversions of related values, into two instances of `t`, give
values that are related at `t` itself; and values related at `t`, each converted from its instance to one signature,
give related values. The two go together: inside a functor the direction changes. -/
theorem rel_both (hβ : ∀ b, (β b).Vals) (hρ : ρ.Vals) (hR' : R'.Vals)
    (m₁ : ∀ i, ∀ p ∈ (rs₁ i).fields, MonoR p.2) (m₂ : ∀ i, ∀ p ∈ (rs₂ i).fields, MonoR p.2)
    (wr₁ : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs₁ i).WF (ks' ++ Γ))
    (wr₂ : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs₂ i).WF (ks' ++ Γ)) {t : Sig2} (mt : MonoR t) :
    t.WK (ks ++ Γ) → t.WF (ks ++ Γ) →
    (t.subst (Subst2.inst ks.length ks'.length ts rs₁)).WF (ks' ++ Γ) →
    (t.subst (Subst2.inst ks.length ks'.length ts rs₂)).WF (ks' ++ Γ) →
    (∀ {A : Sig2} {h₁ h₂ : Fn}, A.WF (ks' ++ Γ) →
      Conv A (t.subst (Subst2.inst ks.length ks'.length ts rs₁)) h₁ → Tot A h₁ →
      Conv A (t.subst (Subst2.inst ks.length ks'.length ts rs₂)) h₂ → Tot A h₂ →
      ∀ {a a' b b' : ETm}, A.tr.V β (REnv.ext ks'.length R' ρ) a a' → h₁ a b → h₂ a' b' →
      t.tr.V β (REnv.ext ks.length
        (parR β (REnv.ext ks'.length R' ρ) (ks' ++ Γ) ks ts rs₁ rs₂) ρ) b b') ∧
    (∀ {C' : Sig2} {k₁ k₂ : Fn}, C'.WF (ks' ++ Γ) →
      Conv (t.subst (Subst2.inst ks.length ks'.length ts rs₁)) C' k₁ →
      Conv (t.subst (Subst2.inst ks.length ks'.length ts rs₂)) C' k₂ →
      ∀ {q q' e e' : ETm}, t.tr.V β (REnv.ext ks.length
          (parR β (REnv.ext ks'.length R' ρ) (ks' ++ Γ) ks ts rs₁ rs₂) ρ) q q' → k₁ q e → k₂ q' e' →
      C'.tr.V β (REnv.ext ks'.length R' ρ) e e') := by
  have hρ' : (REnv.ext ks'.length R' ρ).Vals := hR'.ext hρ
  -- without row parameters inside
  have flat : ∀ {t : Sig2}, t.WK (ks ++ Γ) → (∀ j ∈ t.rowFv, ks.length ≤ j) →
      (t.subst (Subst2.inst ks.length ks'.length ts rs₁)).WF (ks' ++ Γ) →
      (∀ {A : Sig2} {h₁ h₂ : Fn}, A.WF (ks' ++ Γ) →
        Conv A (t.subst (Subst2.inst ks.length ks'.length ts rs₁)) h₁ → Tot A h₁ →
        Conv A (t.subst (Subst2.inst ks.length ks'.length ts rs₂)) h₂ → Tot A h₂ →
        ∀ {a a' b b' : ETm}, A.tr.V β (REnv.ext ks'.length R' ρ) a a' → h₁ a b → h₂ a' b' →
        t.tr.V β (REnv.ext ks.length (parR β (REnv.ext ks'.length R' ρ) (ks' ++ Γ) ks ts rs₁ rs₂) ρ) b b') ∧
      (∀ {C' : Sig2} {k₁ k₂ : Fn}, C'.WF (ks' ++ Γ) →
        Conv (t.subst (Subst2.inst ks.length ks'.length ts rs₁)) C' k₁ →
        Conv (t.subst (Subst2.inst ks.length ks'.length ts rs₂)) C' k₂ →
        ∀ {q q' e e' : ETm}, t.tr.V β (REnv.ext ks.length
            (parR β (REnv.ext ks'.length R' ρ) (ks' ++ Γ) ks ts rs₁ rs₂) ρ) q q' → k₁ q e → k₂ q' e' →
        C'.tr.V β (REnv.ext ks'.length R' ρ) e e') := by
    intro t tk hf w₁
    constructor
    · intro A h₁ h₂ wA c₁ _ c₂ _ a a' b b' ha k₁ k₂
      rw [V_closed tk hf rs₁]
      rw [inst_rows_out (rs' := rs₁) hf] at c₂
      exact c₁.coherent c₂ wA w₁ hβ hρ' ha k₁ k₂
    · intro C' k₁ k₂ wC' c₁ c₂ q q' e e' hq l₁ l₂
      rw [V_closed tk hf rs₁] at hq
      rw [inst_rows_out (rs' := rs₁) hf] at c₂
      exact c₁.coherent c₂ w₁ wC' hβ hρ' hq l₁ l₂
  induction mt with
  | val => intro tk _ w₁ _; exact flat tk (fun _ h => by simp [Sig2.rowFv] at h) w₁
  | typ => intro tk _ w₁ _; exact flat tk (fun _ h => by simp [Sig2.rowFv] at h) w₁
  | @rcomp r mr ih =>
    -- the rows of the two instances can be converted into the given one and back, so what one side accepts, it accepts
    -- from related values
    intro tk tw w₁ w₂
    obtain ⟨In, Out⟩ := ih tk tw w₁ w₂
    have v₁ : ((Sig2.str r).subst (Subst2.inst ks.length ks'.length ts rs₁)).WF (ks' ++ Γ) := w₁
    have v₂ : ((Sig2.str r).subst (Subst2.inst ks.length ks'.length ts rs₂)).WF (ks' ++ Γ) := w₂
    have inst : ∀ rs : Nat → Tail2, (∀ i, ∀ p ∈ (rs i).fields, MonoR p.2) →
        ((Sig2.str r).subst (Subst2.inst ks.length ks'.length ts rs)).WF (ks' ++ Γ) →
        MonoR ((Sig2.str r).subst (Subst2.inst ks.length ks'.length ts rs)) := fun rs m w =>
      mr.subst w fun i p hp => by
        simp only [Subst2.inst] at hp
        split at hp
        · exact m i p hp
        · simp [Tail2.fields] at hp
    constructor
    · intro A h₁ h₂ wA c₁ _ c₂ _ a a' b b' ha k₁ k₂
      have c₁ : Conv A (.rcomp (r.subst _)) h₁ := c₁
      have c₂ : Conv A (.rcomp (r.subst _)) h₂ := c₂
      cases c₁ with
      | @rcomp rA _ _ _ _ a₁ ta₁ b₁ tb₁ g₁ =>
      cases c₂ with
      | rcomp a₂ ta₂ b₂ tb₂ g₂ =>
      obtain ⟨e, e', rfl, rfl, h⟩ := V_rcomp.mp ha
      refine V_rcomp_of ?_ ?_
      · rcases g₁ _ _ k₁ with h' | ⟨rfl, h'⟩
        · exact .inl h'
        · refine .inr ⟨e, h'.symm, fun y y' hy => ?_⟩
          have iy := side hβ hρ hR' wr₁ wr₂ mr tw hy
          obtain ⟨z, hz⟩ := tb₂ y' iy.2
          exact (h y z (Out v₁ (Conv.refl (inst rs₁ m₁ v₁) v₁) b₂ hy ⟨rfl, iy.1⟩ hz)).1
      · rcases g₂ _ _ k₂ with h' | ⟨rfl, h'⟩
        · exact .inl h'
        · refine .inr ⟨e', h'.symm, fun y y' hy => ?_⟩
          have iy := side hβ hρ hR' wr₁ wr₂ mr tw hy
          obtain ⟨z, hz⟩ := tb₁ y iy.1
          exact (h z y' (Out v₂ b₁ (Conv.refl (inst rs₂ m₂ v₂) v₂) hy hz ⟨rfl, iy.2⟩)).2
    · intro C' k₁ k₂ wC' c₁ c₂ q q' e e' hq l₁ l₂
      have c₁ : Conv (.rcomp (r.subst _)) C' k₁ := c₁
      have c₂ : Conv (.rcomp (r.subst _)) C' k₂ := c₂
      cases c₁ with
      | @rcomp _ rC _ _ _ a₁ ta₁ b₁ tb₁ g₁ =>
      cases c₂ with
      | rcomp a₂ ta₂ b₂ tb₂ g₂ =>
      obtain ⟨d, d', rfl, rfl, h⟩ := V_rcomp.mp hq
      refine V_rcomp_of ?_ ?_
      · rcases g₁ _ _ l₁ with h' | ⟨rfl, h'⟩
        · exact .inl h'
        · refine .inr ⟨d, h'.symm, fun y y' hy => ?_⟩
          have iy := Inh.l hβ hρ' hy
          obtain ⟨z, hz⟩ := tb₂ y' (Inh.r hβ hρ' hy)
          exact (h y z (In v₁ (Conv.refl (inst rs₁ m₁ v₁) v₁) (idR_tot _) b₂ tb₂ hy ⟨rfl, iy⟩ hz)).1
      · rcases g₂ _ _ l₂ with h' | ⟨rfl, h'⟩
        · exact .inl h'
        · refine .inr ⟨d', h'.symm, fun y y' hy => ?_⟩
          have iy := Inh.r hβ hρ' hy
          obtain ⟨z, hz⟩ := tb₁ y (Inh.l hβ hρ' hy)
          exact (h z y' (In v₂ b₁ tb₁ (Conv.refl (inst rs₂ m₂ v₂) v₂) (idR_tot _) hy hz ⟨rfl, iy⟩)).2
  | @fct s x ms mx ih₁ ih₂ =>
    intro tk tw w₁ w₂
    rw [fct_inst] at w₁ w₂
    obtain ⟨Is, Es⟩ := ih₁ tk.1 tw.2.1 w₁.2.1 w₂.2.1
    obtain ⟨Ix, Ex⟩ := ih₂ tk.2 tw.2.2.2 w₁.2.2.2 w₂.2.2.2
    constructor
    · intro A h₁ h₂ wA c₁ _ c₂ _ a a' b b' ha k₁ k₂
      rw [fct_inst] at c₁ c₂
      cases c₁ with
      | fct gd₁ gc₁ td₁ tc₁ g₁ =>
      cases c₂ with
      | fct gd₂ gc₂ td₂ tc₂ g₂ =>
      obtain ⟨-, -, ha⟩ := V_fct.mp ha
      obtain ⟨i₁, a₁⟩ := g₁ _ _ k₁
      obtain ⟨i₂, a₂⟩ := g₂ _ _ k₂
      refine V_fct.mpr ⟨i₁, i₂, fun y y' hy => ?_⟩
      have iy := side hβ hρ hR' wr₁ wr₂ ms tw.2.1 hy
      obtain ⟨z, hz⟩ := td₁ y iy.1
      obtain ⟨z', hz'⟩ := td₂ y' iy.2
      obtain ⟨q, q', hq, hq', hQ⟩ := ha z z' (Es wA.2.1 gd₁ gd₂ hy hz hz')
      obtain ⟨r, hr⟩ := tc₁ q (Inh.l hβ hρ' hQ)
      obtain ⟨r', hr'⟩ := tc₂ q' (Inh.r hβ hρ' hQ)
      exact ⟨r, r', a₁ _ _ _ _ hz hq hr, a₂ _ _ _ _ hz' hq' hr', Ix wA.2.2.2 gc₁ tc₁ gc₂ tc₂ hQ hr hr'⟩
    · intro C' k₁ k₂ wC' c₁ c₂ q q' e e' hq l₁ l₂
      rw [fct_inst] at c₁ c₂
      cases c₁ with
      | fct gd₁ gc₁ td₁ tc₁ g₁ =>
      cases c₂ with
      | fct gd₂ gc₂ td₂ tc₂ g₂ =>
      obtain ⟨-, -, hq⟩ := V_fct.mp hq
      obtain ⟨i₁, a₁⟩ := g₁ _ _ l₁
      obtain ⟨i₂, a₂⟩ := g₂ _ _ l₂
      refine V_fct.mpr ⟨i₁, i₂, fun y y' hy => ?_⟩
      obtain ⟨z, hz⟩ := td₁ y (Inh.l hβ hρ' hy)
      obtain ⟨z', hz'⟩ := td₂ y' (Inh.r hβ hρ' hy)
      obtain ⟨p, p', hp, hp', hP⟩ := hq z z' (Is wC'.2.1 gd₁ td₁ gd₂ td₂ hy hz hz')
      have ip := side hβ hρ hR' wr₁ wr₂ mx tw.2.2.2 hP
      obtain ⟨r, hr⟩ := tc₁ p ip.1
      obtain ⟨r', hr'⟩ := tc₂ p' ip.2
      exact ⟨r, r', a₁ _ _ _ _ hz hp hr, a₂ _ _ _ _ hz' hp' hr', Ex wC'.2.2.2 gc₁ gc₂ hP hr hr'⟩
  | @str r nr _ ih =>
    intro tk tw w₁ w₂
    constructor
    · skip
      intro A h₁ h₂ wA c₁ t₁ c₂ t₂ a a' b b' ha k₁ k₂
      have ib : Ev b b := (c₁.inh t₁ wA w₁ (Inh.l hβ hρ' ha) k₁).val
      have ib' : Ev b' b' := (c₂.inh t₂ wA w₂ (Inh.r hβ hρ' ha) k₂).val
      have ia : Inh A a := (Inh.l hβ hρ' ha)
      have ia' : Inh A a' := (Inh.r hβ hρ' ha)
      have c₁ : Conv A (.str (r.subst _)) h₁ := c₁
      have c₂ : Conv A (.str (r.subst _)) h₂ := c₂
      cases c₁ with
      | @str rA _ _ cs₁ gl₁ hl₁ hc₁ ht₁ tl₁ g₁ =>
      cases c₂ with
      | str cs₂ gl₂ hl₂ hc₂ ht₂ tl₂ g₂ =>
      have g₁ := g₁ _ _ k₁
      have g₂ := g₂ _ _ k₂
      have sh := Shape_sub _ g₁.1
      have sh' := Shape_sub _ g₂.1
      refine V_of_fields r sh sh' nr tw.1.2 (fun l p c hac hm => ?_) fun p j hj => ?_
      · -- a named field
        have h₁ := access_named (Subst2.inst ks.length ks'.length ts rs₁) hac
        have h₂ := access_named (Subst2.inst ks.length ks'.length ts rs₂) hac
        have m₁ := Row2.access_mem h₁
        have m₂ := Row2.access_mem h₂
        have e₁ := hl₁ _ m₁
        have e₂ := hl₂ _ m₂
        simp only at e₁ e₂
        have e : cs₂ l = cs₁ l := by rw [e₁] at e₂; exact (Option.some.inj e₂).symm
        obtain ⟨q, hq⟩ := Row2.access_of_lookup rA wA.1.2 e₁
        obtain ⟨x, x', hx, hx', hV⟩ := V_path q (Row2.access_tr hq) ha
        obtain ⟨y, hy, ky⟩ := g₁.2.1 _ _ _ _ _ _ hq h₁ hx
        obtain ⟨y', hy', ky'⟩ := g₂.2.1 _ _ _ _ _ _ hq h₂ hx'
        have C₂ := hc₂ _ m₂
        have T₂ := ht₂ _ m₂
        simp only [e] at C₂ T₂
        exact ⟨y, y', hy, hy', (ih _ hm
          (((Row2.WK_iff _ _).mp tk).1 _ hm) (Row2.WF_of_fields tw.2.2 _ hm)
          (Row2.WF_of_fields w₁.2.2 _ m₁) (Row2.WF_of_fields w₂.2.2 _ m₂)).1
          (Row2.WF_of_fields wA.2.2 _ (List.mem_of_lookup e₁)) (hc₁ _ m₁) (ht₁ _ m₁) C₂ T₂ hV ky ky'⟩
      · -- the tail
        obtain ⟨u, hu⟩ := shape_tail sh tw.1.2 hj
        obtain ⟨u', hu'⟩ := shape_tail sh' tw.1.2 hj
        refine ⟨u, u', hu, hu', ?_⟩
        have f₁ := fromRec_of wA w₁ tw.1.2 hl₁ hc₁ ht₁ tl₁ hj ia g₁ hu
        have f₂ := fromRec_of wA w₂ tw.1.2 hl₂ hc₂ ht₂ tl₂ hj ia' g₂ hu'
        by_cases hjk : j < ks.length
        · obtain ⟨L, hL⟩ := tail_isRow tw (Row2.tailAccess_tailVar hj) hjk
          simp only [Subst2.inst, hjk, ite_true] at f₁ f₂
          simp only [REnv.ext, hjk, ite_true, parR_row hjk hL]
          have s₁ := shape_at_tail _ g₁.1 tw.1.2 hj hu
          have s₂ := shape_at_tail _ g₂.1 tw.1.2 hj hu'
          simp only [Subst2.inst, hjk, ite_true] at s₁ s₂
          exact ⟨⟨getP_val _ ib hu, s₁⟩, ⟨getP_val _ ib' hu', s₂⟩, rA, a, a', wA, ha, f₁, f₂⟩
        · rw [rigid_env (ks' := ks') (R' := R') hjk]
          simp only [Subst2.inst, hjk, ite_false] at f₁ f₂
          obtain ⟨pA, x, hA, hx, e⟩ := f₁.2 _ _ rfl
          obtain ⟨pA', x', hA', hx', e'⟩ := f₂.2 _ _ rfl
          rw [hA] at hA'; cases hA'
          simp only [ETm.getP, Option.some.injEq] at e e'
          obtain ⟨z, z', hz, hz', hV⟩ := V_path pA (Row2.tailAccess_tr hA) ha
          rw [hx] at hz; cases hz
          rw [hx'] at hz'; cases hz'
          rw [e, e']; exact hV
    · skip
      intro C' k₁ k₂ wC' c₁ c₂ q q' e e' hq l₁ l₂
      have c₁ : Conv (.str (r.subst _)) C' k₁ := c₁
      have c₂ : Conv (.str (r.subst _)) C' k₂ := c₂
      cases c₁ with
      | @str _ r' _ cs₁ gl₁ hl₁ hc₁ ht₁ tl₁ g₁ =>
      cases c₂ with
      | str cs₂ gl₂ hl₂ hc₂ ht₂ tl₂ g₂ =>
      have g₁ := g₁ _ _ l₁
      have g₂ := g₂ _ _ l₂
      refine V_of_fields r' g₁.1 g₂.1 wC'.1.1 wC'.1.2 (fun l p' c' hac hm => ?_) fun p' π hπ => ?_
      · have e₁ := hl₁ _ hm
        have e₂ := hl₂ _ hm
        simp only at e₁ e₂
        obtain ⟨p₁, a₁⟩ := Row2.access_of_lookup _ w₁.1.2 e₁
        obtain ⟨p₂, a₂⟩ := Row2.access_of_lookup _ w₂.1.2 e₂
        by_cases hin : l ∈ r.labels
        · -- named in `C`
          obtain ⟨⟨l', c⟩, hlc, el⟩ := List.mem_map.mp hin
          simp only at el; subst el
          obtain ⟨p, hp⟩ := Row2.access_of_lookup r tw.1.2 (Row2.lookup_of_mem nr hlc)
          have b₁ := access_named (Subst2.inst ks.length ks'.length ts rs₁) hp
          have b₂ := access_named (Subst2.inst ks.length ks'.length ts rs₂) hp
          rw [a₁, Option.some.injEq, Prod.mk.injEq] at b₁
          rw [a₂, Option.some.injEq, Prod.mk.injEq] at b₂
          obtain ⟨x, x', hx, hx', hV⟩ := V_path p (Row2.access_tr hp) hq
          obtain ⟨y, hy, ky⟩ := g₁.2.1 _ _ _ _ _ _ a₁ hac (b₁.1 ▸ hx)
          obtain ⟨y', hy', ky'⟩ := g₂.2.1 _ _ _ _ _ _ a₂ hac (b₂.1 ▸ hx')
          have C₁ := hc₁ _ hm
          have C₂ := hc₂ _ hm
          simp only [b₁.2] at C₁
          simp only [b₂.2] at C₂
          have W₁ := Row2.WF_of_fields w₁.2.2 _ (List.mem_of_lookup e₁)
          have W₂ := Row2.WF_of_fields w₂.2.2 _ (List.mem_of_lookup e₂)
          simp only [b₁.2] at W₁
          simp only [b₂.2] at W₂
          exact ⟨y, y', hy, hy', (ih _ hlc
            (((Row2.WK_iff _ _).mp tk).1 _ hlc) (Row2.WF_of_fields tw.2.2 _ hlc) W₁ W₂).2
            (Row2.WF_of_fields wC'.2.2 _ hm) C₁ C₂ hV ky ky'⟩
        · -- from the rows
          have b₁ := a₁
          have b₂ := a₂
          rw [access_tail _ hin tw.1.2, Option.bind_eq_some_iff] at b₁ b₂
          obtain ⟨⟨p, j⟩, hj, b₁⟩ := b₁
          obtain ⟨⟨_, _⟩, hj', b₂⟩ := b₂
          rw [hj] at hj'; cases hj'
          obtain ⟨⟨i₁, X₁⟩, d₁, b₁⟩ := Option.map_eq_some_iff.mp b₁
          obtain ⟨⟨i₂, X₂⟩, d₂, b₂⟩ := Option.map_eq_some_iff.mp b₂
          simp only [Prod.mk.injEq] at b₁ b₂
          by_cases hjk : j < ks.length
          case neg => simp [Subst2.inst, hjk, Tail2.acc] at d₁
          simp only [Subst2.inst, hjk, ite_true] at d₁ d₂
          obtain ⟨L, hL⟩ := tail_isRow tw (Row2.tailAccess_tailVar hj) hjk
          obtain ⟨u, u', hu, hu', hV⟩ := V_path p (Row2.tailAccess_tr hj) hq
          simp only [FTy.V, REnv.ext, hjk, ite_true, parR_row hjk hL] at hV
          obtain ⟨-, -, rA, a, a', wA, hA, f₁, f₂⟩ := hV
          obtain ⟨pA, A, x, y, h, r₁, H₁, T₁, hx, hy, kx⟩ := f₁.1 _ _ _ d₁
          obtain ⟨pA', A', x', y', h', r₂, H₂, T₂, hx', hy', kx'⟩ := f₂.1 _ _ _ d₂
          rw [r₁] at r₂; cases r₂
          obtain ⟨z, z', hz, hz', hV⟩ := V_path pA (Row2.access_tr r₁) hA
          rw [hx] at hz; cases hz
          rw [hx'] at hz'; cases hz'
          have mono : ∀ {t : Tail2} {i X}, (∀ p ∈ t.fields, MonoR p.2) → t.acc l = some (i, X) → MonoR X :=
            fun {t i X} h hX => by
              cases t with
              | var _ => simp [Tail2.acc] at hX
              | nest s => exact h _ (Row2.access_mem (r := s) hX)
          obtain ⟨v, hv, kv⟩ := g₁.2.1 _ _ _ _ _ y a₁ hac (by
            rw [← b₁.1, getP_append, hu]; exact hy)
          obtain ⟨v', hv', kv'⟩ := g₂.2.1 _ _ _ _ _ y' a₂ hac (by
            rw [← b₂.1, getP_append, hu']; exact hy')
          have C₁ := hc₁ _ hm
          have C₂ := hc₂ _ hm
          simp only [← b₁.2] at C₁
          simp only [← b₂.2] at C₂
          have W₁ := Row2.WF_of_fields w₁.2.2 _ (List.mem_of_lookup e₁)
          have W₂ := Row2.WF_of_fields w₂.2.2 _ (List.mem_of_lookup e₂)
          simp only [← b₁.2] at W₁
          simp only [← b₂.2] at W₂
          have wA' := Row2.WF_of_fields wA.2.2 _ (Row2.access_mem r₁)
          have wc := Row2.WF_of_fields wC'.2.2 _ hm
          exact ⟨v, v', hv, hv', (Conv.comp (mono (m₁ j) d₁) H₁ C₁ wA' W₁ wc).coherent
            (Conv.comp (mono (m₂ j) d₂) H₂ C₂ wA' W₂ wc) wA' wc hβ hρ' hV ⟨y, kx, kv⟩ ⟨y', kx', kv'⟩⟩
      · -- the tail
        have tv := Row2.tailAccess_tailVar hπ
        have t₁ : (r.subst (Subst2.inst ks.length ks'.length ts rs₁)).tailVar = some π := by
          rcases tl₁ with h | h
          · rw [tv] at h; cases h
          · rw [← h, tv]
        have t₂ : (r.subst (Subst2.inst ks.length ks'.length ts rs₂)).tailVar = some π := by
          rcases tl₂ with h | h
          · rw [tv] at h; cases h
          · rw [← h, tv]
        obtain ⟨p₁, a₁⟩ := Row2.tailAccess_of_tailVar _ w₁.1.2 t₁
        obtain ⟨p₂, a₂⟩ := Row2.tailAccess_of_tailVar _ w₂.1.2 t₂
        have b₁ := a₁
        have b₂ := a₂
        rw [tailAccess_sub _ tw.1.2, Option.bind_eq_some_iff] at b₁ b₂
        obtain ⟨⟨p, j⟩, hj, b₁⟩ := b₁
        obtain ⟨⟨_, _⟩, hj', b₂⟩ := b₂
        rw [hj] at hj'; cases hj'
        obtain ⟨⟨i₁, π₁⟩, d₁, b₁⟩ := Option.map_eq_some_iff.mp b₁
        obtain ⟨⟨i₂, π₂⟩, d₂, b₂⟩ := Option.map_eq_some_iff.mp b₂
        simp only [Prod.mk.injEq] at b₁ b₂
        obtain ⟨s₁, rfl⟩ := b₁
        obtain ⟨s₂, rfl⟩ := b₂
        obtain ⟨u, u', hu, hu', hV⟩ := V_path p (Row2.tailAccess_tr hj) hq
        have out : ∀ {x x' : ETm}, u.getP i₁ = some x → u'.getP i₂ = some x' →
            REnv.ext ks'.length R' ρ π₂ x x' → ∃ a a', e.getP p' = some a ∧ e'.getP p' = some a' ∧
              REnv.ext ks'.length R' ρ π₂ a a' := fun {x x'} h h' hr =>
          ⟨x, x', g₁.2.2 _ _ _ _ a₁ hπ (by rw [← s₁, getP_append, hu]; exact h),
            g₂.2.2 _ _ _ _ a₂ hπ (by rw [← s₂, getP_append, hu']; exact h'), hr⟩
        by_cases hjk : j < ks.length
        · obtain ⟨L, hL⟩ := tail_isRow tw (Row2.tailAccess_tailVar hj) hjk
          simp only [FTy.V, REnv.ext, hjk, ite_true, parR_row hjk hL] at hV
          obtain ⟨-, -, rA, a, a', wA, hA, f₁, f₂⟩ := hV
          simp only [Subst2.inst, hjk, ite_true] at d₁ d₂
          obtain ⟨pA, x, r₁, hx, hy⟩ := f₁.2 _ _ d₁
          obtain ⟨pA', x', r₂, hx', hy'⟩ := f₂.2 _ _ d₂
          rw [r₁] at r₂; cases r₂
          obtain ⟨z, z', hz, hz', hV⟩ := V_path pA (Row2.tailAccess_tr r₁) hA
          rw [hx] at hz; cases hz
          rw [hx'] at hz'; cases hz'
          exact out hy hy' hV
        · simp only [Subst2.inst, hjk, ite_false, Tail2.tacc, Option.some.injEq, Prod.mk.injEq] at d₁ d₂
          obtain ⟨rfl, e₁⟩ := d₁
          obtain ⟨rfl, -⟩ := d₂
          refine out rfl rfl ?_
          have := rigid_env (ks := ks) (ks' := ks') (ρ := ρ) (R' := R') hjk
            (parR β (REnv.ext ks'.length R' ρ) (ks' ++ Γ) ks ts rs₁ rs₂)
          rw [← e₁, ← this]; exact hV

end Main

/-! ## The coercions of an instance -/

open Interp

/-- Rows that may be chosen for `ks` in context `Δ`: they fit (labels and levels), and their fields have
no binders; they may have row components. -/
structure RowsOk (Δ : Ctx2) (ks : List Kind2) (ts : Nat → Ty) (rs : Nat → Tail2) : Prop where
  tys : ∀ i (hi : i < ks.length), ks[i] = .ty → (ts i).WK Δ
  fits : WitFits Δ ks rs
  wf : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs i).WK Δ ∧ (rs i).WF Δ
  mono : ∀ i, ∀ p ∈ (rs i).fields, MonoR p.2

/-- `c` is the coercion for `∀ks. s → C ≤ ∀ks'. s' → C'` that instantiates `ks` by `ts` and `rs`: the
checker's coercions for the domain and the result, put together as `cS` does. -/
def FctInst (Γ : Ctx2) (ks : List Kind2) (s C : Sig2) (ks' : List Kind2) (s' C' : Sig2) (ts : Nat → Ty)
    (rs : Nat → Tail2) (c : Tm) : Prop :=
  ∃ (K : Nat) (m₀ : LV K) (cd cc : Tm),
    (cfns m₀).c (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) = some cd ∧
    (cfns m₀).cA (ks' ++ Γ) (.ex [] (C.subst (Subst2.inst ks.length ks'.length ts rs))) (.ex [] C') = some cc ∧
    c.erase = .lam (.tlam (.lam (.app cc.erase (.app (.tapp (.var 1)) (.app cd.erase (.var 0))))))

/-- `c` is the coercion for `∃kx. a ≤ ∃ky. b` that hides `ts` and `rs`. -/
def SealInst (Γ : Ctx2) (kx : List Kind2) (a : Sig2) (ky : List Kind2) (b : Sig2) (ts : Nat → Ty)
    (rs : Nat → Tail2) (c : Tm) : Prop :=
  ∃ (K : Nat) (m₀ : LV K) (k : Tm),
    (cfns m₀).c (kx ++ Γ) a (b.subst (Subst2.inst ky.length kx.length ts rs)) = some k ∧
    c.erase = .lam (.unpack (.var 0) (.pack (.app k.erase (.var 0))))

theorem fct_ev {cd cc v : ETm} (hd : ∀ γ, cd.sub γ = cd) (hc : ∀ γ, cc.sub γ = cc) (hv : Ev v v) :
    Ev (.app (.lam (.tlam (.lam (.app cc (.app (.tapp (.var 1)) (.app cd (.var 0))))))) v)
      (.tlam (.lam (.app cc (.app (.tapp (v.ren (· + 1))) (.app cd (.var 0)))))) := by
  rw [lam_ev hv]
  simp only [ETm.sub1, ETm.sub, hd, hc, ETm.up, ETm.cons]
  exact .tlam

theorem body_ev {cd cc v y r : ETm} (hd : ∀ γ, cd.sub γ = cd) (hc : ∀ γ, cc.sub γ = cc)
    (h : Ev (.app cc (.app (.tapp v) (.app cd y))) r) :
    Ev ((ETm.app cc (.app (.tapp (v.ren (· + 1))) (.app cd (.var 0)))).sub1 y) r := by
  simp only [ETm.sub1, ETm.sub, hd, hc, ETm.cons, ETm.ren_sub]
  rwa [show (v.sub fun i => ETm.var i) = v from ETm.sub_var v]

theorem gen_closed {K : Nat} {m₀ : LV K} {Γ : Ctx2} {s t : Sig2} {c : Tm} (sk : s.WK Γ) (tk : t.WK Γ)
    (h : (cfns m₀).c Γ s t = some c) (γ : Nat → ETm) : c.erase.sub γ = c.erase :=
  erase_closed c ((cfns_typed m₀).1 _ _ _ _ [] sk tk h) fun i hi => absurd hi (Nat.not_lt_zero i)

theorem gen_closedA {K : Nat} {m₀ : LV K} {Γ : Ctx2} {x y : ASig2} {c : Tm} (sk : x.WK Γ) (tk : y.WK Γ)
    (h : (cfns m₀).cA Γ x y = some c) (γ : Nat → ETm) : c.erase.sub γ = c.erase :=
  erase_closed c ((cfns_typed m₀).2 _ _ _ _ [] sk tk h) fun i hi => absurd hi (Nat.not_lt_zero i)

/-- **The choice of rows for a functor cannot be observed.** Two coercions for
`∀ks. s → C ≤ ∀ks'. s' → C'`, with rows `rs₁` and `rs₂`, take related functors to related functors. The
types `ts` are the same for both, as they are read off the argument (`TyRooted`). -/
theorem fct_coherent {Γ : Ctx2} {ks ks' : List Kind2} {s C s' C' : Sig2} {ts : Nat → Ty}
    {rs₁ rs₂ : Nat → Tail2} {c₁ c₂ : Tm} (ms : MonoR s) (mC : MonoR C) (ms' : MonoR s') (mC' : MonoR C')
    (fk : (Sig2.fct ks s (.ex [] C)).WK Γ) (fw : (Sig2.fct ks s (.ex [] C)).WF Γ)
    (gk : (Sig2.fct ks' s' (.ex [] C')).WK Γ) (gw : (Sig2.fct ks' s' (.ex [] C')).WF Γ)
    (o₁ : RowsOk (ks' ++ Γ) ks ts rs₁) (o₂ : RowsOk (ks' ++ Γ) ks ts rs₂)
    (p₁ : Sub2 (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts rs₁)) ∧
      Sub2 (ks' ++ Γ) (C.subst (Subst2.inst ks.length ks'.length ts rs₁)) C')
    (p₂ : Sub2 (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts rs₂)) ∧
      Sub2 (ks' ++ Γ) (C.subst (Subst2.inst ks.length ks'.length ts rs₂)) C')
    (h₁ : FctInst Γ ks s C ks' s' C' ts rs₁ c₁) (h₂ : FctInst Γ ks s C ks' s' C' ts rs₂ c₂)
    {β : String → VRel} {ρ : REnv} (hβ : ∀ b, (β b).Vals) (hρ : ρ.Vals) {v v' : ETm}
    (hv : (Sig2.fct ks s (.ex [] C)).tr.V β ρ v v') :
    (Sig2.fct ks' s' (.ex [] C')).tr.E β ρ (.app c₁.erase v) (.app c₂.erase v') := by
  obtain ⟨_, _, d₁, e₁, hd₁, he₁, r₁⟩ := h₁
  obtain ⟨_, _, d₂, e₂, hd₂, he₂, r₂⟩ := h₂
  obtain ⟨sm₁, sk₁, sw₁⟩ := good_instR o₁.tys o₁.fits.lacks o₁.wf o₁.mono ms fk.1 fw.2.1
  obtain ⟨sm₂, sk₂, sw₂⟩ := good_instR o₂.tys o₂.fits.lacks o₂.wf o₂.mono ms fk.1 fw.2.1
  obtain ⟨cm₁, ck₁, cw₁⟩ := good_instR o₁.tys o₁.fits.lacks o₁.wf o₁.mono mC fk.2 fw.2.2.2
  obtain ⟨cm₂, ck₂, cw₂⟩ := good_instR o₂.tys o₂.fits.lacks o₂.wf o₂.mono mC fk.2 fw.2.2.2
  obtain ⟨D₁, T₁⟩ := cfns_convR _ ms' sm₁ gk.1 gw.2.1 sk₁ sw₁ p₁.1 hd₁
  obtain ⟨D₂, T₂⟩ := cfns_convR _ ms' sm₂ gk.1 gw.2.1 sk₂ sw₂ p₂.1 hd₂
  obtain ⟨E₁, U₁⟩ := cfns_convAR _ cm₁ mC' ck₁ cw₁ gk.2 gw.2.2.2 p₁.2 he₁
  obtain ⟨E₂, U₂⟩ := cfns_convAR _ cm₂ mC' ck₂ cw₂ gk.2 gw.2.2.2 p₂.2 he₂
  have kd₁ := gen_closed gk.1 sk₁ hd₁
  have kd₂ := gen_closed gk.1 sk₂ hd₂
  have ke₁ := gen_closedA (x := .ex [] _) ck₁ gk.2 he₁
  have ke₂ := gen_closedA (x := .ex [] _) ck₂ gk.2 he₂
  obtain ⟨vv, vv'⟩ := V_vals hβ _ hρ hv
  rw [r₁, r₂]
  refine ⟨_, _, fct_ev kd₁ ke₁ vv, fct_ev kd₂ ke₂ vv', _, _, rfl, rfl, fun R' hR' => ?_⟩
  refine ⟨_, _, .lam, .lam, _, _, rfl, rfl, fun y y' hy => ?_⟩
  have hρ' : (REnv.ext ks'.length R' ρ).Vals := hR'.ext hρ
  -- the arguments
  obtain ⟨z, iz, hz⟩ := T₁ y (Inh.l hβ hρ' hy)
  obtain ⟨z', iz', hz'⟩ := T₂ y' (Inh.r hβ hρ' hy)
  have wr₁ := fun i hi L hk => (o₁.wf i hi L hk).2
  have wr₂ := fun i hi L hk => (o₂.wf i hi L hk).2
  have hZ := (rel_both hβ hρ hR' o₁.mono o₂.mono wr₁ wr₂ ms fk.1 fw.2.1 sw₁ sw₂).1 gw.2.1 D₁ T₁ D₂ T₂ hy ⟨iz, hz⟩ ⟨iz', hz'⟩
  -- the functor's results, for a choice of two rows
  obtain ⟨b, b', rfl, rfl, hb⟩ := hv
  have res : ∀ {r₁ r₂ : Nat → Tail2} {z z' : ETm},
      s.tr.V β (REnv.ext ks.length (parR β (REnv.ext ks'.length R' ρ) (ks' ++ Γ) ks ts r₁ r₂) ρ) z z' →
      ∃ g g' q q', Ev b (.lam g) ∧ Ev b' (.lam g') ∧ Ev (g.sub1 z) (.pack q) ∧ Ev (g'.sub1 z') (.pack q') ∧
        C.tr.V β (REnv.ext ks.length (parR β (REnv.ext ks'.length R' ρ) (ks' ++ Γ) ks ts r₁ r₂) ρ) q q' := by
    intro r₁ r₂ z z' hz
    obtain ⟨_, _, f₁, f₂, g, g', rfl, rfl, hg⟩ := hb _ (parR_vals (Δ := ks' ++ Γ) (ks := ks) (ts := ts)
      (rs₁ := r₁) (rs₂ := r₂) hβ hρ')
    obtain ⟨_, _, a₁, a₂, q, q', rfl, rfl, R₀, -, hq⟩ := hg z z' hz
    rw [List.length_nil, ext_zero] at hq
    exact ⟨g, g', q, q', f₁, f₂, a₁, a₂, hq⟩
  obtain ⟨g, g', q, q', f₁, f₂, a₁, a₂, hq⟩ := res hZ
  have qv := V_vals hβ _ ((parR_vals (Δ := ks' ++ Γ) (ks := ks) (ts := ts) (rs₁ := rs₁) (rs₂ := rs₂)
    hβ hρ').ext (n := ks.length) hρ) hq
  obtain ⟨in₁, in₂⟩ := side hβ hρ hR' wr₁ wr₂ mC fw.2.2.2 hq
  -- the results converted
  have step : ∀ {cc cd w y z g q e : ETm}, (∀ γ, cd.sub γ = cd) → (∀ γ, cc.sub γ = cc) →
      Ev (.app cd y) z → Ev w (.lam g) → Ev (g.sub1 z) (.pack q) → Ev q q → Ev (.app cc (.pack q)) (.pack e) →
      Ev ((ETm.app cc (.app (.tapp ((ETm.tlam w).ren (· + 1))) (.app cd (.var 0)))).sub1 y) (.pack e) := by
    intro cc cd w y z g q e hd hc hz hw hg qv he
    refine body_ev hd hc ?_
    cases he with
    | app k₁ k₂ k₃ =>
    cases (Ev.pack qv).det k₂
    exact .app k₁ (.app (.tapp .tlam hw) hz hg) k₃
  obtain ⟨e, ie, he⟩ := U₁ q in₁
  obtain ⟨e', ie', he'⟩ := U₂ q' in₂
  refine ⟨_, _, step kd₁ ke₁ hz f₁ a₁ qv.1 he, step kd₂ ke₂ hz' f₂ a₂ qv.2 he', _, _, rfl, rfl, REnv.none,
    REnv.none_vals, ?_⟩
  rw [List.length_nil, ext_zero]
  exact (rel_both hβ hρ hR' o₁.mono o₂.mono wr₁ wr₂ mC fk.2 fw.2.2.2 cw₁ cw₂).2 gw.2.2.2 E₁ E₂ hq ⟨ie, he⟩ ⟨ie', he'⟩

/-- **What a seal hides cannot be observed.** Two coercions for `∃kx. a ≤ ∃ky. b` that hide different rows
take related packages to related packages. -/
theorem seal_coherent {Γ : Ctx2} {kx ky : List Kind2} {a b : Sig2} {ts : Nat → Ty} {rs₁ rs₂ : Nat → Tail2}
    {c₁ c₂ : Tm} (ma : MonoR a) (mb : MonoR b) (ak : a.WK (kx ++ Γ)) (aw : a.WF (kx ++ Γ))
    (bk : b.WK (ky ++ Γ)) (bw : b.WF (ky ++ Γ))
    (o₁ : RowsOk (kx ++ Γ) ky ts rs₁) (o₂ : RowsOk (kx ++ Γ) ky ts rs₂)
    (p₁ : Sub2 (kx ++ Γ) a (b.subst (Subst2.inst ky.length kx.length ts rs₁)))
    (p₂ : Sub2 (kx ++ Γ) a (b.subst (Subst2.inst ky.length kx.length ts rs₂)))
    (h₁ : SealInst Γ kx a ky b ts rs₁ c₁) (h₂ : SealInst Γ kx a ky b ts rs₂ c₂)
    {β : String → VRel} {ρ : REnv} (hβ : ∀ b, (β b).Vals) (hρ : ρ.Vals) {v v' : ETm}
    (hv : (ASig2.ex kx a).tr.V β ρ v v') :
    (ASig2.ex ky b).tr.E β ρ (.app c₁.erase v) (.app c₂.erase v') := by
  obtain ⟨_, _, k₁, hk₁, r₁⟩ := h₁
  obtain ⟨_, _, k₂, hk₂, r₂⟩ := h₂
  obtain ⟨m₁, i₁, w₁⟩ := good_instR o₁.tys o₁.fits.lacks o₁.wf o₁.mono mb bk bw
  obtain ⟨m₂, i₂, w₂⟩ := good_instR o₂.tys o₂.fits.lacks o₂.wf o₂.mono mb bk bw
  obtain ⟨D₁, T₁⟩ := cfns_convR _ ma m₁ ak aw i₁ w₁ p₁ hk₁
  obtain ⟨D₂, T₂⟩ := cfns_convR _ ma m₂ ak aw i₂ w₂ p₂ hk₂
  have c₁' := gen_closed ak i₁ hk₁
  have c₂' := gen_closed ak i₂ hk₂
  obtain ⟨vv, vv'⟩ := V_vals hβ _ hρ hv
  obtain ⟨x, x', rfl, rfl, R', hR', hx⟩ := hv
  have hρ' : (REnv.ext kx.length R' ρ).Vals := hR'.ext hρ
  obtain ⟨xv, xv'⟩ := V_vals hβ _ hρ' hx
  obtain ⟨z, iz, hz⟩ := T₁ x (Inh.l hβ hρ' hx)
  obtain ⟨z', iz', hz'⟩ := T₂ x' (Inh.r hβ hρ' hx)
  have run : ∀ {k x z : ETm}, (∀ γ, k.sub γ = k) → Ev x x → Ev (.app k x) z →
      Ev (.app (.lam (.unpack (.var 0) (.pack (.app k (.var 0))))) (.pack x)) (.pack z) := by
    intro k x z hk hx h
    rw [lam_ev (.pack hx)]
    simp only [ETm.sub1, ETm.sub, hk, ETm.cons]
    refine .unpack (.pack hx) ?_
    simp only [ETm.sub1, ETm.sub, hk, ETm.cons, ETm.up]
    exact .pack h
  rw [r₁, r₂]
  exact ⟨_, _, run c₁' xv hz, run c₂' xv' hz', z, z', rfl, rfl, _,
    parR_vals (Δ := kx ++ Γ) (ks := ky) (ts := ts) (rs₁ := rs₁) (rs₂ := rs₂) hβ hρ',
    (rel_both hβ hρ hR' o₁.mono o₂.mono (fun i hi L hk => (o₁.wf i hi L hk).2) (fun i hi L hk => (o₂.wf i hi L hk).2)
      mb bk bw w₁ w₂).1 aw D₁ T₁ D₂ T₂ hx ⟨iz, hz⟩ ⟨iz', hz'⟩⟩

/-! ## The checker's own coercions -/

/-- The official coercion between functors is one of these. -/
theorem coeT_fctInst {Γ : Ctx2} {ks ks' : List Kind2} {s C s' C' : Sig2} {c : Tm}
    (gk : (Sig2.fct ks' s' (.ex [] C')).WK Γ) (gw : (Sig2.fct ks' s' (.ex [] C')).WF Γ)
    (hne : Sig2.fct ks s (.ex [] C) ≠ .fct ks' s' (.ex [] C'))
    (h : coeT Γ (.fct ks s (.ex [] C)) (.fct ks' s' (.ex [] C')) = some c) :
    ∃ ts rs, FctInst Γ ks s C ks' s' C' ts rs c ∧ WitGood (ks' ++ Γ) ks (ts, rs) ∧
      WitFits (ks' ++ Γ) ks rs := by
  simp only [coeT] at h
  rw [cfns] at h
  simp only [cS, hne, ite_false] at h
  split at h
  case isFalse => cases h
  split at h
  · cases h
  rename_i ts rs hp
  split at h
  case h_2 => cases h
  rename_i cd cc hd hc
  simp only [Option.some.injEq] at h
  refine ⟨ts, rs, ⟨_, _, cd, cc, hd, by rw [ex_subst] at hc; exact hc, by rw [← h]; rfl⟩, ?_, ?_⟩
  · exact firstOk_good gk.1 gw.2.1 (Option.filter_eq_some_iff.mp hp).1
  · exact witFitsB_sound (pickFct_spec hp).2.1

end RowModules
