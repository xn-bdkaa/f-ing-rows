import RowModules.InterpFct
import RowModules.SubWSound

/-!
# Libraries: signatures that contain functors with row parameters (2026-12-23)

`InterpFct.lean` proves the checker complete for one functor, or one seal, whose bodies have no binders inside.
Here the signature is a whole library (`Lib`): nested structures, signature components and row components that
contain such functors, anywhere. On libraries the official checker accepts every pair that the
specification relates:
* `leT_lib_complete`, `leT_iff_lib`: for `Σ ≤ Σ'`; so it decides `SubW` there, and is transitive (`leT_trans_lib`).
* `leAT_lib_complete`: for sealing with `∃ky. Σ'`, when what matching has to find occurs as in `ExFO`.

The two are proved together (`lib_complete`), by induction on the checker's termination measure.
-/

open RowModules

namespace Interp

/-- A library: values, types, and first-order functors, in structures and in signature and row components. -/
inductive Lib : Sig2 → Prop
  | val {t} : Lib (.val t)
  | typ {t} : Lib (.typ t)
  | str {r : Row2} : r.labels.Nodup → (∀ p ∈ r.fields, Lib p.2) → Lib (.str r)
  | rcomp {r : Row2} : r.labels.Nodup → (∀ p ∈ r.fields, Lib p.2) → Lib (.rcomp r)
  | sig {ks : List Kind2} {a : Sig2} : Lib a → TyRooted ks a → a.RowFO ks.length → Lib (.sig (.ex ks a))
  | fct {ks kx : List Kind2} {s C : Sig2} : FctFO ks s kx C → TyRooted kx C → C.RowFO kx.length →
      Lib (.fct ks s (.ex kx C))

/-! ## Libraries are closed under instantiating types and emptying rows -/

/-- Its rows have no fields. -/
def NoFields (σ : Subst2) : Prop := ∀ i, (σ.row i).fields = []

theorem NoFields.lift {σ : Subst2} (h : NoFields σ) (n : Nat) : NoFields (σ.lift n) := fun i => by
  simp only [Subst2.lift]
  split
  · rfl
  · rw [Tail2.shift, Tail2.rename_fields, h]; rfl

theorem noFields_inst (n m : Nat) (ts : Nat → Ty) : NoFields (Subst2.inst n m ts nilRows) := fun i => by
  simp only [Subst2.inst]; split <;> rfl

theorem RowFO_of_noFields {n : Nat} : ∀ {r : Row2}, r.fields = [] → r.RowFO n
    | .nil, _ => trivial
    | .cons _ _ _, h => by simp [Row2.fields] at h
    | .tail (.var _), _ => trivial
    | .tail (.nest r), h => RowFO_of_noFields (r := r) h

theorem shift_rowFv {n j : Nat} {t : Tail2} (h : j ∈ (t.shift n).rowFv) : n ≤ j := by
  rw [Tail2.shift, Tail2.rename_eq_subst] at h
  obtain ⟨i, -, hj⟩ := Tail2.mem_rowFv_subst _ _ _ h
  simp only [Subst2.ofRen, Tail2.rowFv, List.mem_singleton] at hj
  omega

theorem fv_lift {σ : Subst2} {n : Nat} {s : Sig2} (h : ∀ j ∈ s.rowFv, n ≤ j) :
    ∀ j ∈ (s.subst (σ.lift n)).rowFv, n ≤ j := fun j hj => by
  obtain ⟨i, hi, hj⟩ := Sig2.mem_rowFv_subst _ _ _ hj
  have := h i hi
  simp only [Subst2.lift, show ¬ i < n by omega, ite_false] at hj
  exact shift_rowFv hj

mutual
  theorem RowFO_lift {σ : Subst2} (hσ : NoFields σ) {n : Nat} : ∀ {s : Sig2}, s.RowFO n →
      (s.subst (σ.lift n)).RowFO n
    | .val _, _ | .typ _, _ => trivial
    | .str r, h => RowFO_liftR hσ (r := r) h
    | .sig x, h => fv_lift (s := .sig x) h
    | .rcomp r, h => fv_lift (s := .rcomp r) h
    | .fct ks s x, h => fv_lift (s := .fct ks s x) h
  theorem RowFO_liftR {σ : Subst2} (hσ : NoFields σ) {n : Nat} : ∀ {r : Row2}, r.RowFO n →
      (r.subst (σ.lift n)).RowFO n
    | .nil, _ => trivial
    | .cons _ s r, ⟨hs, hr⟩ => ⟨RowFO_lift hσ hs, RowFO_liftR hσ hr⟩
    | .tail (.var j), _ => RowFO_of_noFields (r := .tail _) (hσ.lift n j)
    | .tail (.nest r), h => RowFO_liftR hσ (r := r) h
end

theorem TyRooted_lift {ks : List Kind2} {s : Sig2} (h : TyRooted ks s) (σ : Subst2) :
    TyRooted ks (s.subst (σ.lift ks.length)) := fun i hi hk => by
  obtain ⟨p, hp⟩ := h i hi hk
  refine ⟨p, ?_⟩
  rw [Sig2.lookupPath_subst _ p hp]
  simp [Sig2.subst, Ty.subst, Subst2.lift, Subst.lift, hi]

/-- Substituting under both binder lists, before or after they are exchanged. -/
theorem pull_lift (σ : Subst2) (a n : Nat) (C : Sig2) :
    (C.subst ((σ.lift n).lift a)).rename (pull a n 0) = (C.rename (pull a n 0)).subst ((σ.lift a).lift n) := by
  rw [Sig2.rename_subst, Sig2.subst_rename]
  refine Sig2.subst_ext ⟨fun i => ?_, fun i => ?_⟩ C
  · simp only [Subst2.postRen, Subst2.precomp, Subst2.lift, Subst.lift, pull]
    by_cases h : i < a
    · simp only [h, ite_true, show ¬ i + n < n by omega, ite_false, Ty.rename, Nat.add_sub_cancel, Ty.shift]
      simp only [pull, h, ite_true]
    · by_cases h' : i < a + n
      · simp only [h, h', ite_true, ite_false, show i - a < n by omega, Ty.rename, Ty.shift]
        simp only [pull, show ¬ i - a + a < a by omega, show i - a + a < a + n by omega, ite_true, ite_false]
        congr 1; omega
      · simp only [h, h', ite_false, show ¬ i - a < n by omega, show ¬ i + 0 < n by omega,
          show ¬ i + 0 - n < a by omega, Ty.shift, Ty.rename_rename]
        rw [show i + 0 - n - a = i - a - n by omega]
        exact Ty.rename_ext (fun x => by
          simp only [pull, show ¬ x + n + a < a by omega, show ¬ x + n + a < a + n by omega, ite_false]; omega) _
  · simp only [Subst2.postRen, Subst2.precomp, Subst2.lift, pull]
    by_cases h : i < a
    · simp only [h, ite_true, show ¬ i + n < n by omega, ite_false, Tail2.rename, Nat.add_sub_cancel, Tail2.shift]
      simp only [pull, h, ite_true]
    · by_cases h' : i < a + n
      · simp only [h, h', ite_true, ite_false, show i - a < n by omega, Tail2.rename, Tail2.shift]
        simp only [pull, show ¬ i - a + a < a by omega, show i - a + a < a + n by omega, ite_true, ite_false]
        congr 1; omega
      · simp only [h, h', ite_false, show ¬ i - a < n by omega, show ¬ i + 0 < n by omega,
          show ¬ i + 0 - n < a by omega, Tail2.shift, Tail2.rename_rename]
        rw [show i + 0 - n - a = i - a - n by omega]
        congr 1; funext x
        simp only [pull, show ¬ x + n + a < a by omega, show ¬ x + n + a < a + n by omega, ite_false]; omega

theorem FctFO.lift {ks kx : List Kind2} {s C : Sig2} (f : FctFO ks s kx C) {σ : Subst2} (hσ : NoFields σ)
    {Δ : Ctx2} (w : (s.subst (σ.lift ks.length)).WF Δ) {Δ' : Ctx2}
    (w' : (C.subst ((σ.lift ks.length).lift kx.length)).WF Δ') :
    FctFO ks (s.subst (σ.lift ks.length)) kx (C.subst ((σ.lift ks.length).lift kx.length)) where
  dom := Mono_subst f.dom w fun i p hp => by rw [hσ.lift _ i] at hp; cases hp
  cod := Mono_subst f.cod w' fun i p hp => by rw [(hσ.lift _).lift _ i] at hp; cases hp
  tys := TyRooted_lift f.tys σ
  rows := f.rows.imp (fun h => by rw [pull_lift]; exact RowFO_lift (hσ.lift _) h) id

theorem Lib.subst {s : Sig2} (h : Lib s) : ∀ {σ : Subst2} {Δ : Ctx2}, NoFields σ → (s.subst σ).WF Δ →
    Lib (s.subst σ) := by
  have flds : ∀ {r : Row2} {σ : Subst2}, NoFields σ → ∀ p ∈ (r.subst σ).fields, ∃ q ∈ r.fields,
      p = (q.1, q.2.subst σ) := fun {r σ} hσ p hp => by
    rw [Row2.subst_fields] at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact ⟨q, hq, rfl⟩
    · cases ht : r.tailVar with
      | none => rw [ht] at hp; cases hp
      | some j => rw [ht] at hp; simp only [hσ j] at hp; cases hp
  induction h with
  | val => exact fun _ _ => .val
  | typ => exact fun _ _ => .typ
  | str _ _ ih =>
    intro σ Δ hσ w
    refine .str w.1.1 fun p hp => ?_
    have wp := Row2.WF_of_fields w.2.2 p hp
    obtain ⟨q, hq, rfl⟩ := flds hσ p hp
    exact ih q hq hσ wp
  | rcomp _ _ ih =>
    intro σ Δ hσ w
    refine .rcomp w.1.1 fun p hp => ?_
    have wp := Row2.WF_of_fields w.2.2 p hp
    obtain ⟨q, hq, rfl⟩ := flds hσ p hp
    exact ih q hq hσ wp
  | sig _ t f ih => exact fun hσ w => .sig (ih (hσ.lift _) w.2) (TyRooted_lift t _) (RowFO_lift hσ f)
  | fct f t g => exact fun hσ w => .fct (f.lift hσ w.2.1 w.2.2.2) (TyRooted_lift t _) (RowFO_lift (hσ.lift _) g)

/-! ## Completeness -/

theorem Lib.fields {r : Row2} (h : Lib (.str r)) : r.labels.Nodup ∧ ∀ p ∈ r.fields, Lib p.2 := by
  cases h with | str a b => exact ⟨a, b⟩

theorem lib_complete {K : Nat} : ∀ m₀ : LV K,
    (∀ {Γ : Ctx2} {a b : Sig2}, LexF (K + 2) (muS maxLv K a b 1) m₀.v → Lib a → Lib b → a.WK Γ → a.WF Γ →
      b.WK Γ → b.WF Γ → a.tl maxLv ≤ K → b.tl maxLv ≤ K → Sub2 Γ a b → (fns m₀).le Γ a b = true) ∧
    ∀ {Γ : Ctx2} {kx ky : List Kind2} {a b : Sig2}, LexF (K + 2) (muA maxLv K (.ex kx a) (.ex ky b)) m₀.v →
      Lib a → Lib b → TyRooted ky b → b.RowFO ky.length → (ASig2.ex kx a).WK Γ → (ASig2.ex kx a).WF Γ →
      (ASig2.ex ky b).WK Γ → (ASig2.ex ky b).WF Γ → (ASig2.ex kx a).tl maxLv ≤ K → (ASig2.ex ky b).tl maxLv ≤ K →
      ASub2 Γ (.ex kx a) (.ex ky b) → (fns m₀).leA Γ (.ex kx a) (.ex ky b) = true := by
  intro m₀
  induction m₀ using (InvImage.wf LV.v (lexF_wf (K + 2))).induction with
  | _ m₀ ih =>
  refine ⟨fun {Γ a b} hm la lb ak aw bk bw ta tb h => ?_,
    fun {Γ kx ky a b} hm la lb ty fo ak aw bk bw ta tb h => ?_⟩
  · -- records, compared at the measure `mm`
    have rec_ : ∀ {r r' : Row2} {mm : LV K}, LexF (K + 2) mm.v m₀.v → LexF (K + 2) (muR maxLv K r r') mm.v →
        Lib (.str r) → Lib (.str r') → (Sig2.str r).WK Γ → (Sig2.str r).WF Γ → (Sig2.str r').WK Γ →
        (Sig2.str r').WF Γ → r.tl maxLv ≤ K → r'.tl maxLv ≤ K → Sub2 Γ (.str r) (.str r') →
        leR (fns mm) Γ r r' = true := by
      intro r r' mm h₀ hr lr lr' rk rw' sk sw tr tr' d
      obtain ⟨t, f⟩ := Sub2.str_inv' d
      simp only [leR, Bool.and_eq_true, List.all_eq_true]
      refine ⟨Row2.tailLeB_complete t, fun p hp => ?_⟩
      obtain ⟨s₁, hm₁, d₁⟩ := f (l := p.1) (s₂ := p.2) hp
      have hl : r.lookup p.1 = some s₁ := Row2.lookup_of_mem lr.fields.1 hm₁
      simp only [hl]
      exact (ih mm h₀).1 (lexF_trans (dec_field hl hp) hr) (lr.fields.2 _ hm₁) (lr'.fields.2 _ hp)
        (((Row2.WK_iff _ _).mp rk).1 _ hm₁) (Row2.WF_of_fields rw'.2.2 _ hm₁)
        (((Row2.WK_iff _ _).mp sk).1 _ hp) (Row2.WF_of_fields sw.2.2 _ hp)
        (Nat.le_trans (Row2.fields_tl r _ hm₁) tr) (Nat.le_trans (Row2.fields_tl r' _ hp) tr') d₁
    cases la with
    | fct f t g =>
      obtain ⟨_, h'⟩ := h
      cases lb with
      | fct f' t' g' =>
        exact fns_fct_complete hm ta tb f.dom f.cod f'.dom f'.cod ak aw bk bw f.tys (f.rows' _) t' g'
          ⟨_, h'⟩
      | _ => cases h'
    | val => obtain ⟨_, h'⟩ := h; cases h'; rw [fns]; simp [leS]
    | typ => obtain ⟨_, h'⟩ := h; cases h'; rw [fns]; simp [leS]
    | str n f =>
      cases lb with
      | str n' f' =>
        rw [fns]
        simp only [leS]
        split
        · rfl
        try simp only [hm, dite_true]
        exact rec_ hm (dec_str _ _) (.str n f) (.str n' f') ak aw bk bw ta tb h
      | _ => obtain ⟨_, h'⟩ := h; cases h'
    | rcomp n f =>
      cases lb with
      | rcomp n' f' =>
        rw [fns]
        simp only [leS]
        split
        · rfl
        rename_i hne
        try simp only [hm, dite_true]
        obtain ⟨_, h'⟩ := h
        cases h' with
        | refl => exact absurd rfl hne
        | rcomp h₁ h₂ =>
          simp only [Bool.and_eq_true]
          exact ⟨rec_ hm (dec_rcomp₁ _ _) (.str n f) (.str n' f') ak aw bk bw ta tb ⟨_, h₁⟩,
            rec_ hm (dec_rcomp₂ _ _) (.str n' f') (.str n f) bk bw ak aw tb ta ⟨_, h₂⟩⟩
      | _ => obtain ⟨_, h'⟩ := h; cases h'
    | sig l t f =>
      cases lb with
      | sig l' t' f' =>
        rw [fns]
        simp only [leS]
        split
        · rfl
        rename_i hne
        try simp only [hm, dite_true]
        obtain ⟨_, h'⟩ := h
        cases h' with
        | refl => exact absurd rfl hne
        | sig h₁ h₂ =>
          simp only [Bool.and_eq_true]
          exact ⟨(ih ⟨_⟩ hm).2 (dec_sig₁ _ _) l l' t' f' ak aw bk bw ta tb ⟨_, h₁⟩,
            (ih ⟨_⟩ hm).2 (dec_sig₂ _ _) l' l t f bk bw ak aw tb ta ⟨_, h₂⟩⟩
      | _ => obtain ⟨_, h'⟩ := h; cases h'
  · exact fns_leA_ex' hm (fun ts hd Bk Bw at' bt' d =>
      (ih ⟨muA maxLv K (.ex kx a) (.ex ky b)⟩ hm).1 hd la (lb.subst (noFields_inst _ _ _) Bw) ak aw.2 Bk Bw at' bt' d) ak aw.2 bk bw ty fo ta tb h

/-- **On libraries the checker accepts all that the specification allows.** -/
theorem leT_lib_complete {Γ : Ctx2} {a b : Sig2} (la : Lib a) (lb : Lib b) (ak : a.WK Γ) (aw : a.WF Γ)
    (bk : b.WK Γ) (bw : b.WF Γ) (h : Sub2 Γ a b) : leT Γ a b = true :=
  (lib_complete _).1 (mvec_tag (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.lt_succ_self 1))
    la lb ak aw bk bw (Nat.le_max_left _ _) (Nat.le_max_right _ _) h

/-- **Sealing a library is complete.** -/
theorem leAT_lib_complete {Γ : Ctx2} {kx ky : List Kind2} {a b : Sig2} (la : Lib a) (lb : Lib b)
    (ty : TyRooted ky b) (fo : b.RowFO ky.length) (ak : (ASig2.ex kx a).WK Γ) (aw : (ASig2.ex kx a).WF Γ)
    (bk : (ASig2.ex ky b).WK Γ) (bw : (ASig2.ex ky b).WF Γ) (h : ASub2 Γ (.ex kx a) (.ex ky b)) :
    leAT Γ (.ex kx a) (.ex ky b) = true :=
  (lib_complete _).2 (muA_tag _ _ _) la lb ty fo ak aw bk bw (Nat.le_max_left _ _) (Nat.le_max_right _ _) h

/-- The checker decides the specification's subtyping on libraries. -/
theorem leT_iff_lib {Γ : Ctx2} {a b : Sig2} (la : Lib a) (lb : Lib b) (ak : a.WK Γ) (aw : a.WF Γ)
    (bk : b.WK Γ) (bw : b.WF Γ) : leT Γ a b = true ↔ SubW Γ a b :=
  ⟨leT_soundW ak aw bk bw, fun h => leT_lib_complete la lb ak aw bk bw h.sub2⟩

theorem leAT_iff_lib {Γ : Ctx2} {kx ky : List Kind2} {a b : Sig2} (la : Lib a) (lb : Lib b)
    (ty : TyRooted ky b) (fo : b.RowFO ky.length) (ak : (ASig2.ex kx a).WK Γ) (aw : (ASig2.ex kx a).WF Γ)
    (bk : (ASig2.ex ky b).WK Γ) (bw : (ASig2.ex ky b).WF Γ) :
    leAT Γ (.ex kx a) (.ex ky b) = true ↔ ASubW Γ (.ex kx a) (.ex ky b) :=
  ⟨leAT_soundW ak aw bk bw, fun h => leAT_lib_complete la lb ty fo ak aw bk bw h.asub2⟩

/-- Transitivity, through any signature. -/
theorem leT_trans_lib {Γ : Ctx2} {a b c : Sig2} (la : Lib a) (lc : Lib c) (ak : a.WK Γ) (aw : a.WF Γ)
    (ck : c.WK Γ) (cw : c.WF Γ) (h₁ : leT Γ a b = true) (h₂ : leT Γ b c = true) : leT Γ a c = true :=
  leT_lib_complete la lc ak aw ck cw ((leT_sound h₁).trans (leT_sound h₂))

/-! ## A hidden row used inside a functor of the result (2026-12-23)

Outside the theorems. `F ≤ Gc` and `Gc ≤ G` were accepted and `F ≤ G` was not: the demand on the parameter comes
from the domain of `R`, through the hidden row (`solveHid`). -/
namespace HidTest
def rr (fs : List (Label × Sig2)) (t : Option Nat := none) : Sig2 := .str (Row2.ofFlat fs t)
def fn (a b : Sig2) : Sig2 := .fct [] a (.ex [] b)
def I : Sig2 := .val .int
def Id1 : Sig2 := .fct [.row ⟨[], 0⟩] (rr [] (some 0)) (.ex [] (rr [] (some 0)))
def A : Sig2 := fn (rr []) (rr [("G", Id1), ("a", I)])
def B : Sig2 := fn (rr []) (rr [("a", I)])
def F : Sig2 := .fct [.row ⟨["p"], 0⟩] (rr [("p", I)] (some 0)) (.ex [] (rr [("H", rr [] (some 0)), ("R", fn (rr [("x", B)]) (rr []))]))
def G (r : Nat) : Sig2 := .fct [] (rr [("p", I), ("x", A)]) (.ex [.row ⟨[], r⟩] (rr [("H", rr [] (some 0)), ("R", fn (rr [] (some 0)) (rr []))]))
def Gc : Sig2 := .fct [] (rr [("p", I), ("x", A)]) (.ex [] (rr [("H", rr [("x", B)]), ("R", fn (rr [("x", B)]) (rr []))]))
#guard leT [] F Gc && leT [] Gc (G 0) && leT [] F (G 0) && leT [] F (G 1)
end HidTest

end Interp
