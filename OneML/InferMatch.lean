import OneML.FunctorsLarge
import OneML.InferTools

/-!
# Matching a module against a signature, as an algorithm (for `OneML/Infer.lean`)

`matchA`: which types the abstract types and the rest of a signature stand for. `selfA`: the type of a module that has the signature.
-/

namespace OneML.Principal

open Ty

/-! ## Lists of types -/

def AllK (P : Ty → Kind → Prop) : List Ty → List Kind → Prop
  | [], [] => True
  | t :: L, κ :: ks => P t κ ∧ AllK P L ks
  | _, _ => False

namespace AllK

variable {P Q : Ty → Kind → Prop}

theorem imp (h : ∀ t κ, P t κ → Q t κ) : ∀ {L : List Ty} {ks : List Kind}, AllK P L ks → AllK Q L ks
  | [], [], _ => trivial
  | _ :: _, _ :: _, h' => ⟨h _ _ h'.1, imp h h'.2⟩
  | [], _ :: _, h' | _ :: _, [], h' => h'.elim

theorem map (f : Ty → Ty) (h : ∀ t κ, P t κ → Q (f t) κ) : ∀ {L : List Ty} {ks : List Kind}, AllK P L ks → AllK Q (L.map f) ks
  | [], [], _ => trivial
  | _ :: _, _ :: _, h' => ⟨h _ _ h'.1, map f h h'.2⟩
  | [], _ :: _, h' | _ :: _, [], h' => h'.elim

theorem append : ∀ {L L' : List Ty} {ks ks' : List Kind}, AllK P L ks → AllK P L' ks' → AllK P (L ++ L') (ks ++ ks')
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, h' => ⟨h.1, append h.2 h'⟩
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => h.elim

theorem length : ∀ {L : List Ty} {ks : List Kind}, AllK P L ks → L.length = ks.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [length h.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem get : ∀ {L : List Ty} {ks : List Kind}, AllK P L ks → ∀ {i : Nat} {κ : Kind}, ks[i]? = some κ → P (L.getD i .nil) κ
  | _ :: _, _ :: _, h, 0, _, e => by simp at e; subst e; exact h.1
  | _ :: L, _ :: ks, h, i + 1, _, e => by simpa using get h.2 (i := i) (by simpa using e)
  | [], [], _, _, _, e => by simp at e
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => h.elim

theorem of_get : ∀ {L : List Ty} {ks : List Kind}, L.length = ks.length → (∀ i κ, ks[i]? = some κ → P (L.getD i .nil) κ) → AllK P L ks
  | [], [], _, _ => trivial
  | t :: L, κ :: ks, h, h' => ⟨h' 0 κ rfl, of_get (by simpa using h) fun i κ' e => by simpa using h' (i + 1) κ' (by simpa using e)⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h

end AllK

def ownL (L : List Ty) (i : Nat) : Ty := L.getD i .nil

def encL : List Ty → Den
  | [] => .nil
  | t :: L => .bind (.sm t) (encL L)

def decL : Den → List Ty
  | .bind d Γ => d.ty :: decL Γ
  | _ => []

theorem dec_enc : ∀ L : List Ty, decL (encL L) = L
  | [] => rfl
  | t :: L => by simp [encL, decL, Den.ty, dec_enc L]

theorem encL_fill (θ : Nat → Ty) : ∀ L : List Ty, (encL L).fillIn θ = encL (L.map (fillIn θ))
  | [] => rfl
  | t :: L => by simp [encL, Den.fillIn, encL_fill θ L]

theorem encL_inj {L L' : List Ty} (h : encL L = encL L') : L = L' := by rw [← dec_enc L, h, dec_enc]

abbrev Pats (n : Nat) (U : Unks) (K : List Kind) : List Ty → List Kind → Prop := AllK fun t κ => Pat n U K t κ

abbrev WFs (K : List Kind) : List Ty → List Kind → Prop := AllK fun t κ => t.WF K κ

abbrev ListShape (K ks : List Kind) : Shape := fun U n d => ∃ L, d = encL L ∧ Pats n U K L ks

theorem ownL_map (θ : Nat → Ty) (L : List Ty) : ownL (L.map (fillIn θ)) = fun i => (ownL L i).fillIn θ := funext fun i => by
  unfold ownL; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases L[i]? <;> rfl

section
variable {n : Nat} {U : Unks} {K ks : List Kind} {L : List Ty}

theorem Pats.low (h : Pats n U K L ks) : (encL L).Low n := by
  induction L generalizing ks with
  | nil => trivial
  | cons t L ih => cases ks with
    | nil => exact h.elim
    | cons κ ks => exact ⟨h.1.2, ih h.2⟩

theorem Pats.sub {n' : Nat} {U' : Unks} {S : Nat → Ty} (hS : IsSub n U n' U' S) (h : Pats n U K L ks) : Pats n' U' K (L.map (fillIn S)) ks :=
  h.map _ fun _ _ h => ⟨sub_PWF hS h.1 h.2, sub_low hS h.2, fun e => fill_known (h.3 e)⟩

theorem Pats.after {n' : Nat} {U' : Unks} {S : Nat → Ty} (hS : IsSub n U n' U' S) (h : Pats n U K L ks) (θ' : Nat → Ty) :
    (L.map (fillIn S)).map (fillIn θ') = L.map (fillIn (Principal.after n U S θ')) := by
  induction L generalizing ks with
  | nil => rfl
  | cons t L ih => cases ks with
    | nil => exact h.elim
    | cons κ ks => simp only [List.map_cons]; rw [ih h.2, Ans.fill_after (n' := n') (fun i hi => (hS i hi).1) θ' h.1.1 h.1.2]

theorem Pats.local (h : Pats n U K L ks) {θ θ₂ : Nat → Ty} (he : ∀ i, i < n → θ i = θ₂ i) : L.map (fillIn θ) = L.map (fillIn θ₂) := by
  induction L generalizing ks with
  | nil => rfl
  | cons t L ih => cases ks with
    | nil => exact h.elim
    | cons κ ks => simp only [List.map_cons]; rw [ih h.2, fill_low h.1.2 he]

theorem Pats.wf (h : Pats n U K L ks) {θ : Nat → Ty} (hθ : Sol U θ) : WFs K (L.map (fillIn θ)) ks := h.map _ fun _ _ h => fillIn_WF hθ h.1

theorem Pats.own (h : Pats n U K L ks) : OwnOK n U K ks (ownL L) := fun i => by
  cases e : ks[i]? with
  | some κ => exact .inl ⟨κ, rfl, h.get e⟩
  | none => exact .inr ⟨rfl, by
      have h₁ := List.getElem?_eq_none_iff.mp e
      unfold ownL; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.length]; exact h₁)]; rfl⟩

end

/-! ## Steps -/

abbrev NilShape : Shape := fun _ _ d => d = .nil

/-- A condition -/
abbrev AskC (n : Nat) (U : Unks) (A : (Nat → Ty) → Prop) := Ask n U NilShape fun θ g => g = .nil ∧ A θ

section
variable {n : Nat} {U : Unks} {O : Shape} {K : List Kind}

/-- First a condition -/
def Ask.check {A : (Nat → Ty) → Prop} {P₂ : (Nat → Ty) → Den → Prop} (a : AskC n U A) (hl : Local n P₂)
    (k : ∀ n' U' S, n ≤ n' → IsSub n U n' U' S → Ask n' U' O fun θ' => P₂ (Principal.after n U S θ')) : Ask n U O fun θ g => A θ ∧ P₂ θ g :=
  Option.bind a fun a => Ask.congr (P := fun θ g => ∃ d : Den, (d = .nil ∧ A θ) ∧ P₂ θ g) (fun _ _ _ => ⟨fun ⟨_, ⟨_, h⟩, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨_, ⟨rfl, h⟩, h'⟩⟩) <|
    .after (P₂ := fun θ _ g => P₂ θ g) (fun _ => hl) a fun n' U' S _ hn hS _ _ => k n' U' S hn hS

def AskC.true {A : (Nat → Ty) → Prop} (h : ∀ θ, Sol U θ → A θ) : AskC n U A := .pure .nil rfl trivial fun θ g hθ => ⟨(·.1), fun e => ⟨e, h θ hθ⟩⟩

def AskC.false {A : (Nat → Ty) → Prop} (h : ∀ θ, Sol U θ → ¬ A θ) : AskC n U A := .no fun θ _ hθ h' => h θ hθ h'.2

/-- `t` and `t'` must be equal. -/
def AskC.eq {κ : Kind} [hκ : κ.NotCon] (t t' : Ty) (h : PWF U K t κ) (h' : PWF U K t' κ) (hl : ∀ i ∈ t.unks, i < n) (hl' : ∀ i ∈ t'.unks, i < n) : AskC n U fun θ => t.fillIn θ = t'.fillIn θ :=
  some (.congr (fun θ g _ => ⟨fun ⟨e, h⟩ => ⟨e, h ⟨K, κ, t, t'⟩ (List.mem_singleton.mpr rfl)⟩, fun ⟨e, h⟩ => ⟨e, fun e he => by rw [List.mem_singleton.mp he]; exact h⟩⟩)
    (.solveAll [⟨K, κ, t, t'⟩] fun e he => by rw [List.mem_singleton.mp he]; exact ⟨⟨h, h', hκ.ne⟩, fun i hi => hi.elim (hl i) (hl' i)⟩))

theorem look_ty {l : String} : ∀ {t : Ty}, t.WF K .ty → t.look l = none
  | .cons _ _ _, h => h.elim
  | .int, _ | .bool, _ | .con _, _ | .unk _, _ | .arr _ _, _ | .typ _, _ | .rcd _, _ | .nil, _ | .app _ _, _ | .lam _ _, _ | .bv _ _, _ => rfl

theorem look_con {l : String} {m : Nat} : ∀ {t : Ty}, t.WF K (.con m) → t.look l = none
  | .con _, _ | .lam _ _, _ => rfl

/-- A field, or a type field -/
def wrap : Bool → Ty → Ty
  | true, a => .typ a
  | false, a => a

/-- `r` must have the field `l`. -/
def Ask.look {P₂ : (Nat → Ty) → Ty → Den → Prop} {κ : Kind} (w : Bool) (l : String) (r : Ty) (hr : PWF U K r κ) (hlr : ∀ i ∈ r.unks, i < n) (hl : ∀ a, Local n fun θ => P₂ θ a)
    (k : ∀ n' U' S a, n ≤ n' → IsSub n U n' U' S → PWF U' K a .ty → (∀ i ∈ a.unks, i < n') → Ask n' U' O fun θ' => P₂ (Principal.after n U S θ') (a.fillIn θ')) :
    Ask n U O fun θ g => ∃ a : Ty, a.WF K .ty ∧ (r.fillIn θ).look l = some (wrap w a) ∧ P₂ θ a g :=
  match κ, hr with
  | .ty, hr => .no fun θ g hθ ⟨a, _, h, _⟩ => by rw [look_ty (fillIn_WF hθ hr)] at h; cases h
  | .con _, hr => .no fun θ g hθ ⟨a, _, h, _⟩ => by rw [look_con (fillIn_WF hθ hr)] at h; cases h
  | .row ls, hr =>
    if h : l ∈ ls then .no fun θ g hθ ⟨a, _, h', _⟩ => by rw [look_of_WF (fillIn_WF hθ hr) h] at h'; cases h' else
    Ask.congr (P := fun θ g => ∃ a r' : Ty, a.WF K .ty ∧ r'.WF K (.row (l :: ls)) ∧ r.fillIn θ = r'.insert l (wrap w a) ∧ P₂ θ a g)
      (fun θ g hθ => ⟨fun ⟨a, r', ha, hr', e, h⟩ => ⟨a, ha, by rw [e, look_insert (look_of_WF hr' List.mem_cons_self)], h⟩,
        fun ⟨a, ha, e, h⟩ => ⟨a, _, ha, (WF_look (fillIn_WF hθ hr) e).2.2, (insert_look_without (fillIn_WF hθ hr) e).symm, h⟩⟩) <|
    .expect (P₂ := fun θ a _ g => P₂ θ a g) K K (.row ls) .ty (.row (l :: ls)) r (fun a r' => .cons l (wrap w a) r') (fun a r' => r'.insert l (wrap w a)) hr hlr
      (fun _ _ _ ha hr' => ⟨h, by cases w <;> exact ha, hr'⟩) (fun _ _ _ h => (List.mem_append.mp h).imp (fun h => by cases w <;> exact h) id) (fun _ _ _ => by cases w <;> rfl)
      (fun a _ => hl a) fun n' U' S a _ hn hS ha _ hla _ => k n' U' S a hn hS ha hla

end

/-- The types in the fields `ts`, between `pre` and `post` -/
def typesA {K ks k₁ k₂ : List Kind} {κ : Kind} : (ts : List String) → {n : Nat} → {U : Unks} → (k₀ : List Kind) → (r : Ty) → (pre post : List Ty) → ks = k₁ ++ k₀ ++ ts.map (fun _ => .ty) ++ k₂ → PWF U K r κ → (∀ i ∈ r.unks, i < n) →
    Pats n U K pre (k₁ ++ k₀) → Pats n U K post k₂ →
    Ask n U (ListShape K ks) fun θ g => ∃ L, WFs K L (ts.map fun _ => .ty) ∧ (∀ i l, ts[i]? = some l → (r.fillIn θ).look l = some (.typ (ownL L i))) ∧
      g = encL (pre.map (fillIn θ) ++ L ++ post.map (fillIn θ))
  | [], n, U, k₀, r, pre, post, e, hr, hlr, h₁, h₂ =>
    have hp : Pats n U K (pre ++ post) ks := by rw [e]; simpa using h₁.append h₂
    .pure (encL (pre ++ post)) ⟨_, rfl, hp⟩ hp.low fun θ g hθ => by
      rw [encL_fill, List.map_append]
      constructor
      · rintro ⟨L, hL, _, e⟩; cases L with
        | nil => simpa using e
        | cons _ _ => exact hL.elim
      · intro e; exact ⟨[], trivial, by simp, by simpa using e⟩
  | l :: ts, n, U, k₀, r, pre, post, e, hr, hlr, h₁, h₂ =>
    Ask.congr (P := fun θ g => ∃ a : Ty, a.WF K .ty ∧ (r.fillIn θ).look l = some (wrap true a) ∧ ∃ L, WFs K L (ts.map fun _ => .ty) ∧
        (∀ i l, ts[i]? = some l → (r.fillIn θ).look l = some (.typ (ownL L i))) ∧ g = encL (pre.map (fillIn θ) ++ [a] ++ L ++ post.map (fillIn θ)))
      (fun θ g _ => by
        constructor
        · rintro ⟨a, ha, h, L, hL, h', e⟩
          exact ⟨a :: L, ⟨ha, hL⟩, fun i m hm => by cases i with
            | zero => simp at hm; subst hm; exact h
            | succ i => simpa [ownL] using h' i m (by simpa using hm), by simpa using e⟩
        · rintro ⟨L, hL, h, e⟩
          cases L with
          | nil => exact hL.elim
          | cons a L => exact ⟨a, hL.1, h 0 l rfl, L, hL.2, fun i m hm => by simpa [ownL] using h (i + 1) m (by simpa using hm), by simpa using e⟩) <|
    .look (P₂ := fun θ a g => ∃ L, WFs K L (ts.map fun _ => .ty) ∧ (∀ i l, ts[i]? = some l → (r.fillIn θ).look l = some (.typ (ownL L i))) ∧
        g = encL (pre.map (fillIn θ) ++ [a] ++ L ++ post.map (fillIn θ))) true l r hr hlr
      (fun a θ θ₂ g he ⟨L, h, h', e⟩ => ⟨L, h, by rw [← fill_low hlr he]; exact h', by rw [← h₁.local he, ← h₂.local he]; exact e⟩) fun n' U' S a hn hS ha hla =>
    (typesA (k₁ := k₁) (k₂ := k₂) ts (k₀ ++ [.ty]) (r.fillIn S) (pre.map (fillIn S) ++ [a]) (post.map (fillIn S)) (by rw [e]; simp) (sub_PWF hS hr hlr) (sub_low hS hlr)
      (by rw [← List.append_assoc]; exact (h₁.sub hS).append ⟨.of ha hla, trivial⟩) (h₂.sub hS)).congr fun θ g _ => by
        rw [Ans.fill_after (n' := n') (fun i hi => (hS i hi).1) θ hr hlr, List.map_append, h₁.after hS, h₂.after hS]; rfl

/-! ## Fields that fit -/

theorem Fits_own {K : List Kind} {Γ : Env} {own own' : Nat → Ty} : ∀ {w : WTy} {t : Ty}, (∀ i ∈ w.owns, own i = own' i) → w.Fits K Γ own t → w.Fits K Γ own' t
  | .arr _ _, _, h, ⟨t₁, t₂, e, h₁, h₂⟩ => ⟨t₁, t₂, e, Is_own (fun i hi => h i (List.mem_append_left _ hi)) h₁, Fits_own (fun i hi => h i (List.mem_append_right _ hi)) h₂⟩
  | .rcd a, _, h, ⟨t₁, e, h₁, h₂⟩ => ⟨t₁, e, Fits_own (w := a) h h₁, h₂⟩
  | .cons _ _ _, _, h, ⟨⟨t₁, e, h₁⟩, h₂⟩ => ⟨⟨t₁, e, Fits_own (fun i hi => h i (List.mem_append_left _ hi)) h₁⟩, Fits_own (fun i hi => h i (List.mem_append_right _ hi)) h₂⟩
  | .nil, _, _, _ | .same _ _, _, _, _ => trivial
  | .own i, _, h, h' => Is_own (w := .own i) h h'
  | .typ a, _, h, h' => Is_own (w := .typ a) h h'
  | .ownA i a, _, h, h' => Is_own (w := .ownA i a) h h'
  | .pathA x ls a, _, h, h' => Is_own (w := .pathA x ls a) h h'
  | .int, _, _, h | .bool, _, _, h | .path _ _, _, _, h | .bv _ _, _, _, h => h

def FitsM (K : List Kind) (Γ : Den) (own : Nat → Ty) (w : WTy) (t : Ty) (θ : Nat → Ty) : Prop := w.Fits K (envOf (Γ.fillIn θ)) (fun j => (own j).fillIn θ) (t.fillIn θ)

section
variable {n n' : Nat} {U U' : Unks} {S : Nat → Ty} {K ks : List Kind} {Γ : Den} {own : Nat → Ty}

theorem FitsM.after (hS : IsSub n U n' U' S) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) (ho : OwnOK n U K ks own) (w : WTy) {t : Ty} {κ : Kind} (ht : PWF U K t κ) (hl : ∀ i ∈ t.unks, i < n) (θ' : Nat → Ty) :
    FitsM K (Γ.fillIn S) (fun i => (own i).fillIn S) w (t.fillIn S) θ' ↔ FitsM K Γ own w t (Principal.after n U S θ') := by
  unfold FitsM; rw [Den.fill_after hS θ' hΓ hΓl, ho.after hS θ', Ans.fill_after (n' := n') (fun i hi => (hS i hi).1) θ' ht hl]

theorem FitsM.low (hΓl : Γ.Low n) (ho : OwnOK n U K ks own) {w : WTy} {t : Ty} (hl : ∀ i ∈ t.unks, i < n) {θ θ₂ : Nat → Ty} (he : ∀ i, i < n → θ i = θ₂ i)
    (h : FitsM K Γ own w t θ) : FitsM K Γ own w t θ₂ := by
  unfold FitsM at *; rw [Den.fill_low he hΓl, ho.low he, fill_low hl he] at h; exact h

/-- `t` is what `w` means. -/
def isA (w : WTy) {κ : Kind} [κ.NotCon] (Γ : Den) (own : Nat → Ty) (t : Ty) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) (ho : OwnOK n U K ks own) (ht : PWF U K t κ) (hl : ∀ i ∈ t.unks, i < n) :
    AskC n U fun θ => Means K Γ own w θ (t.fillIn θ) :=
  Ask.congr (P := fun θ g => ∃ t' : Ty, t'.WF K κ ∧ Means K Γ own w θ t' ∧ g = .nil ∧ t.fillIn θ = t')
    (fun θ g hθ => ⟨fun ⟨t', _, h, e, e'⟩ => ⟨e, by show Means K Γ own w θ (t.fillIn θ); rw [e']; exact h⟩, fun ⟨e, h⟩ => ⟨_, fillIn_WF hθ ht, h, e, rfl⟩⟩) <|
  AskT.next (P₂ := fun θ t' g => g = .nil ∧ t.fillIn θ = t') (resolve (List.prefix_refl _) w κ Γ own hΓ hΓl ho)
    (fun t' θ θ₂ g he ⟨e, h⟩ => ⟨e, by rw [← fill_low hl he]; exact h⟩) fun n' U' S t' _ hS ht' hlt' =>
  (AskC.eq (t.fillIn S) t' (sub_PWF hS ht hl) ht' (sub_low hS hl) hlt').congr fun θ g _ => by simp only []; rw [Ans.fill_after (n' := n') (fun i hi => (hS i hi).1) θ ht hl]

/-- `w.Ends`, and `t` has the fields `ls₀` -/
def EndsM (K : List Kind) (Γ : Den) (w : WTy) (ls₀ : List String) (t : Ty) (θ : Nat → Ty) : Prop :=
  ∀ x ls, w.same? = some (x, ls) → (∀ l ∈ ls₀, ((t.fillIn θ).look l).isSome) ∧ ls₀.Nodup ∧ RestIs K (envOf (Γ.fillIn θ)) x ls ((t.fillIn θ).without ls₀)

theorem EndsM.iff {w : WTy} {ls₀ : List String} {t : Ty} {θ : Nat → Ty} (h : ∀ l ∈ ls₀, ((t.fillIn θ).look l).isSome) : EndsM K Γ w ls₀ t θ ↔ w.Ends K (envOf (Γ.fillIn θ)) ls₀ (t.fillIn θ) :=
  ⟨fun h' x ls e => (h' x ls e).2, fun h' x ls e => ⟨h, h' x ls e⟩⟩

theorem EndsM.after (hS : IsSub n U n' U' S) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) (w : WTy) (ls₀ : List String) {t : Ty} {κ : Kind} (ht : PWF U K t κ) (hl : ∀ i ∈ t.unks, i < n) (θ' : Nat → Ty) :
    EndsM K (Γ.fillIn S) w ls₀ (t.fillIn S) θ' ↔ EndsM K Γ w ls₀ t (Principal.after n U S θ') := by
  unfold EndsM; rw [Den.fill_after hS θ' hΓ hΓl, Ans.fill_after (n' := n') (fun i hi => (hS i hi).1) θ' ht hl]

theorem EndsM.low (hΓl : Γ.Low n) {w : WTy} {ls₀ : List String} {t : Ty} (hl : ∀ i ∈ t.unks, i < n) {θ θ₂ : Nat → Ty} (he : ∀ i, i < n → θ i = θ₂ i)
    (h : EndsM K Γ w ls₀ t θ) : EndsM K Γ w ls₀ t θ₂ := by
  unfold EndsM at *; rw [Den.fill_low he hΓl, fill_low hl he] at h; exact h

/-- If `w` ends in `...x`, then `t` has the fields `ls₀` and the fields of this rest, and no other. -/
def endsA (w : WTy) (ls₀ : List String) (Γ : Den) (t : Ty) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) (ht : PWF U K t (.row [])) (hl : ∀ i ∈ t.unks, i < n) :
    AskC n U (EndsM K Γ w ls₀ t) :=
  match hw : w.same? with
  | none => .true fun _ _ _ _ e => by rw [hw] at e; cases e
  | some (x, ls) =>
    if hn : ls₀.Nodup then
      Ask.congr (P := fun θ g => ∃ ρ : Ty, ρ.WF K (.row []) ∧ ((∀ l ∈ ls₀, ((t.fillIn θ).look l).isSome) ∧ ρ = (t.fillIn θ).without ls₀) ∧ g = .nil ∧ RestIs K (envOf (Γ.fillIn θ)) x ls ρ)
        (fun θ g hθ => ⟨fun ⟨_, _, ⟨h₁, e'⟩, e, h⟩ => ⟨e, fun x' ls' e₂ => by rw [hw] at e₂; cases e₂; rw [← e']; exact ⟨h₁, hn, h⟩⟩,
          fun ⟨e, h⟩ => ⟨_, WF_without ls₀ hn (fillIn_WF hθ ht) (h x ls hw).1, ⟨(h x ls hw).1, rfl⟩, e, (h x ls hw).2.2⟩⟩) <|
      AskT.next (P₂ := fun θ ρ g => g = .nil ∧ RestIs K (envOf (Γ.fillIn θ)) x ls ρ) (stripA (K := K) [] ls₀ [] t hn ht hl)
        (fun ρ θ θ₂ g he ⟨e, h⟩ => ⟨e, by rw [← Den.fill_low he hΓl]; exact h⟩) fun n' U' S ρ _ hS hρ hlρ =>
        (isA (.same x ls) (Γ.fillIn S) (fun _ => .nil) ρ (Den.sub_PW hS hΓ hΓl) (Den.sub_low hS hΓl) .none hρ hlρ).congr fun θ g _ => by
          dsimp only; rw [← Den.fill_after hS θ hΓ hΓl]; exact Iff.rfl
    else .false fun _ _ h => hn (h x ls hw).2.1

end

def fitsA {K ks : List Kind} : (w : WTy) → {κ : Kind} → [κ.NotCon] → {n : Nat} → {U : Unks} → (Γ : Den) → (own : Nat → Ty) → (t : Ty) → Γ.PW U K → Γ.Low n → OwnOK n U K ks own → PWF U K t κ → (∀ i ∈ t.unks, i < n) →
    AskC n U (FitsM K Γ own w t)
  | .int, _, _, _, _, Γ, own, t, hΓ, hΓl, ho, ht, hl => isA .int Γ own t hΓ hΓl ho ht hl
  | .bool, _, _, _, _, Γ, own, t, hΓ, hΓl, ho, ht, hl => isA .bool Γ own t hΓ hΓl ho ht hl
  | .own i, _, _, _, _, Γ, own, t, hΓ, hΓl, ho, ht, hl => isA (.own i) Γ own t hΓ hΓl ho ht hl
  | .path x ls, _, _, _, _, Γ, own, t, hΓ, hΓl, ho, ht, hl => isA (.path x ls) Γ own t hΓ hΓl ho ht hl
  | .typ a, _, _, _, _, Γ, own, t, hΓ, hΓl, ho, ht, hl => isA (.typ a) Γ own t hΓ hΓl ho ht hl
  | .ownA i a, _, _, _, _, Γ, own, t, hΓ, hΓl, ho, ht, hl => isA (.ownA i a) Γ own t hΓ hΓl ho ht hl
  | .pathA x ls a, _, _, _, _, Γ, own, t, hΓ, hΓl, ho, ht, hl => isA (.pathA x ls a) Γ own t hΓ hΓl ho ht hl
  | .bv m i, _, _, _, _, Γ, own, t, hΓ, hΓl, ho, ht, hl => isA (.bv m i) Γ own t hΓ hΓl ho ht hl
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _ | .same _ _, _, _, _, _, _, _, _, _, _, _, _, _ => .true fun _ _ => trivial
  | .rcd r, .row _, _, _, _, _, _, _, _, _, _, ht, _ => .false fun θ hθ ⟨t₁, e, _⟩ => by have := fillIn_WF hθ ht; rw [e] at this; exact this
  | .arr a b, .row _, _, _, _, _, _, _, _, _, _, ht, _ => .false fun θ hθ ⟨t₁, t₂, e, _⟩ => by have := fillIn_WF hθ ht; rw [e] at this; exact this
  | .rcd r, .ty, _, n, U, Γ, own, t, hΓ, hΓl, ho, ht, hl =>
    Ask.congr (P := fun θ g => ∃ a b : Ty, a.WF K (.row []) ∧ b.WF K .ty ∧ t.fillIn θ = .rcd a ∧ g = .nil ∧ r.Fits K (envOf (Γ.fillIn θ)) (fun j => (own j).fillIn θ) a ∧ r.Ends K (envOf (Γ.fillIn θ)) r.labels a)
      (fun θ g hθ => ⟨fun ⟨a, _, _, _, e, e', h⟩ => ⟨e', a, e, h⟩, fun ⟨e', a, e, h⟩ => ⟨a, .int, by have := fillIn_WF hθ ht; rw [e] at this; exact this, trivial, e, e', h⟩⟩) <|
    .expect (P₂ := fun θ a _ g => g = .nil ∧ r.Fits K (envOf (Γ.fillIn θ)) (fun j => (own j).fillIn θ) a ∧ r.Ends K (envOf (Γ.fillIn θ)) r.labels a) K K .ty (.row []) .ty t (fun a _ => .rcd a) (fun a _ => .rcd a) ht hl
      (fun _ _ _ h _ => h) (fun _ _ _ h => .inl h) (fun _ _ _ => rfl) (fun a _ θ θ₂ g he ⟨e, h⟩ => ⟨e, by rw [← Den.fill_low he hΓl, ← ho.low he]; exact h⟩)
      fun n' U' S a b _ hS ha _ hla _ =>
    have hΓ' := Den.sub_PW hS hΓ hΓl; have hΓl' := Den.sub_low hS hΓl; have ho' := ho.sub hS
    Ask.congr (P := fun θ g => FitsM K (Γ.fillIn S) (fun i => (own i).fillIn S) r a θ ∧ g = .nil ∧ EndsM K (Γ.fillIn S) r r.labels a θ)
      (fun θ g _ => by
        rw [← Den.fill_after hS θ hΓ hΓl, ← ho.after hS θ]
        exact ⟨fun ⟨h, e, h'⟩ => ⟨e, h, (EndsM.iff (Fits_labels r h)).mp h'⟩, fun ⟨e, h, h'⟩ => ⟨h, e, (EndsM.iff (Fits_labels r h)).mpr h'⟩⟩) <|
    .check (fitsA r _ _ a hΓ' hΓl' ho' ha hla) (fun θ θ₂ g he ⟨e, h⟩ => ⟨e, h.low hΓl' hla he⟩) fun n₂ U₂ S₂ _ hS₂ =>
    (endsA r r.labels _ (a.fillIn S₂) (Den.sub_PW hS₂ hΓ' hΓl') (Den.sub_low hS₂ hΓl') (sub_PWF hS₂ ha hla) (sub_low hS₂ hla)).congr fun θ g _ =>
      and_congr Iff.rfl (EndsM.after hS₂ hΓ' hΓl' r r.labels ha hla θ)
  | .rcd r, .con _, h, _, _, _, _, _, _, _, _, _, _ | .arr a b, .con _, h, _, _, _, _, _, _, _, _, _, _ => absurd h.ne id
  | .arr a b, .ty, _, n, U, Γ, own, t, hΓ, hΓl, ho, ht, hl =>
    Ask.congr (P := fun θ g => ∃ t₁ t₂ : Ty, t₁.WF K .ty ∧ t₂.WF K .ty ∧ t.fillIn θ = .arr t₁ t₂ ∧ a.Is K (envOf (Γ.fillIn θ)) (fun j => (own j).fillIn θ) t₁ ∧
        g = .nil ∧ b.Fits K (envOf (Γ.fillIn θ)) (fun j => (own j).fillIn θ) t₂)
      (fun θ g hθ => ⟨fun ⟨t₁, t₂, _, _, e, h₁, e', h₂⟩ => ⟨e', t₁, t₂, e, h₁, h₂⟩,
        fun ⟨e', t₁, t₂, e, h₁, h₂⟩ => ⟨t₁, t₂, by have := fillIn_WF hθ ht; rw [e] at this; exact this.1, by have := fillIn_WF hθ ht; rw [e] at this; exact this.2, e, h₁, e', h₂⟩⟩) <|
    .expect (P₂ := fun θ t₁ t₂ g => a.Is K (envOf (Γ.fillIn θ)) (fun j => (own j).fillIn θ) t₁ ∧ g = .nil ∧ b.Fits K (envOf (Γ.fillIn θ)) (fun j => (own j).fillIn θ) t₂)
      K K .ty .ty .ty t .arr .arr ht hl (fun _ _ _ h h' => ⟨h, h'⟩) (fun _ _ _ h => List.mem_append.mp h) (fun _ _ _ => rfl)
      (fun t₁ t₂ θ θ₂ g he ⟨h, e, h'⟩ => by rw [Den.fill_low he hΓl, ho.low he] at h h'; exact ⟨h, e, h'⟩) fun n₁ U₁ S₁ t₁ t₂ _ hS w₁ w₂ l₁ l₂ =>
    have hΓ' := Den.sub_PW hS hΓ hΓl; have hΓl' := Den.sub_low hS hΓl; have ho' := ho.sub hS
    Ask.congr (P := fun θ g => Means K (Γ.fillIn S₁) (fun i => (own i).fillIn S₁) a θ (t₁.fillIn θ) ∧ g = .nil ∧ FitsM K (Γ.fillIn S₁) (fun i => (own i).fillIn S₁) b t₂ θ)
      (fun θ g _ => by unfold Means FitsM; rw [Den.fill_after hS θ hΓ hΓl, ho.after hS θ]) <|
    .check (isA a _ _ t₁ hΓ' hΓl' ho' w₁ l₁) (fun θ θ₂ g he ⟨e, h⟩ => ⟨e, h.low hΓl' ho' l₂ he⟩) fun n₂ U₂ S₂ _ hS₂ =>
    (fitsA b _ _ (t₂.fillIn S₂) (Den.sub_PW hS₂ hΓ' hΓl') (Den.sub_low hS₂ hΓl') (ho'.sub hS₂) (sub_PWF hS₂ w₂ l₂) (sub_low hS₂ l₂)).congr fun θ g _ =>
      and_congr Iff.rfl (FitsM.after hS₂ hΓ' hΓl' ho' b w₂ l₂ θ)
  | .cons l a r, κ, _, n, U, Γ, own, t, hΓ, hΓl, ho, ht, hl =>
    Ask.congr (P := fun θ g => ∃ t₁ : Ty, t₁.WF K .ty ∧ (t.fillIn θ).look l = some (wrap false t₁) ∧ a.Fits K (envOf (Γ.fillIn θ)) (fun j => (own j).fillIn θ) t₁ ∧
        g = .nil ∧ FitsM K Γ own r t θ)
      (fun θ g hθ => ⟨fun ⟨t₁, _, e, h₁, e', h₂⟩ => ⟨e', ⟨t₁, e, h₁⟩, h₂⟩, fun ⟨e', ⟨t₁, e, h₁⟩, h₂⟩ => ⟨t₁, (by
          have := fillIn_WF hθ ht
          cases κ with
          | row ls => exact (WF_look this e).2.1
          | ty => rw [look_ty this] at e; cases e
          | con _ => rw [look_con this] at e; cases e), e, h₁, e', h₂⟩⟩) <|
    .look (P₂ := fun θ t₁ g => a.Fits K (envOf (Γ.fillIn θ)) (fun j => (own j).fillIn θ) t₁ ∧ g = .nil ∧ FitsM K Γ own r t θ) false l t ht hl
      (fun t₁ θ θ₂ g he ⟨h, e, h'⟩ => ⟨by rw [Den.fill_low he hΓl, ho.low he] at h; exact h, e, h'.low hΓl ho hl he⟩) fun n₁ U₁ S₁ t₁ _ hS w₁ l₁ =>
    have hΓ' := Den.sub_PW hS hΓ hΓl; have hΓl' := Den.sub_low hS hΓl; have ho' := ho.sub hS; have ht' := sub_PWF hS ht hl; have hl' := sub_low hS hl
    Ask.congr (P := fun θ g => FitsM K (Γ.fillIn S₁) (fun i => (own i).fillIn S₁) a t₁ θ ∧ g = .nil ∧ FitsM K (Γ.fillIn S₁) (fun i => (own i).fillIn S₁) r (t.fillIn S₁) θ)
      (fun θ g _ => and_congr (by unfold FitsM; rw [Den.fill_after hS θ hΓ hΓl, ho.after hS θ]) (and_congr Iff.rfl (FitsM.after hS hΓ hΓl ho r ht hl θ))) <|
    .check (fitsA a _ _ t₁ hΓ' hΓl' ho' w₁ l₁) (fun θ θ₂ g he ⟨e, h⟩ => ⟨e, h.low hΓl' ho' hl' he⟩) fun n₂ U₂ S₂ _ hS₂ =>
    (fitsA r _ _ _ (Den.sub_PW hS₂ hΓ' hΓl') (Den.sub_low hS₂ hΓl') (ho'.sub hS₂) (sub_PWF hS₂ ht' hl') (sub_low hS₂ hl')).congr fun θ g _ =>
      and_congr Iff.rfl (FitsM.after hS₂ hΓ' hΓl' ho' r ht' hl' θ)

/-! ## A signature without functor fields -/

/-- Every abstract type that is mentioned is there. -/
def Sig.Scoped (s : Sig) : Prop := ∀ i ∈ s.fields.owns, i < s.kinds.length

instance (s : Sig) : Decidable s.Scoped := inferInstanceAs (Decidable (∀ i ∈ _, _))

theorem ownL_left {L L' : List Ty} {i : Nat} (h : i < L.length) : ownL (L ++ L') i = ownL L i := by
  unfold ownL; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem ownL_last {L : List Ty} {t : Ty} : ownL (L ++ [t]) L.length = t := by unfold ownL; simp [List.getD_eq_getElem?_getD]

/-- What a match says about the abstract types and the rest, except for the fields -/
def Heads (s : Sig) (K : List Kind) (r : Ty) (own : Nat → Ty) : Prop :=
  (∀ i l, s.types[i]? = some l → r.look l = some (.typ (own i))) ∧
    ∀ ls, s.rest = some ls → (∀ l ∈ s.labels, (r.look l).isSome) ∧ own s.types.length = r.without s.labels ∧ (r.without s.labels).WF K (.row (s.labels ++ ls))

theorem Match_iff {s : Sig} {K : List Kind} {Γ : Env} {r : Ty} {own : Nat → Ty} : s.Match K Γ (.rcd r) own ↔ Heads s K r own ∧ s.fields.Fits K Γ own r ∧ s.fields.Ends K Γ s.labels r := by
  constructor
  · rintro ⟨_, e, h₁, h₂, h₃, h₄⟩; cases e
    refine ⟨⟨h₁, fun ls hls => ⟨fun l hl => ?_, h₃ ls hls⟩⟩, h₂, h₄⟩
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hl; rw [h₁ i l hi]; rfl
    · exact Fits_labels _ h₂ l hl
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩; exact ⟨r, rfl, h₁, h₃, fun ls hls => (h₂ ls hls).2, h₄⟩

/-- A module that matches has the fields that the signature names. -/
theorem Heads.labels {s : Sig} {K : List Kind} {Γ : Env} {r : Ty} {own own' : Nat → Ty} (h : Heads s K r own) (h' : s.fields.Fits K Γ own' r) : ∀ l ∈ s.labels, (r.look l).isSome := fun l hl => by
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hl; rw [h.1 i l hi]; rfl
  · exact Fits_labels _ h' l hl

theorem kinds_none {s : Sig} (h : s.rest = none) : s.kinds = s.types.map (fun _ => .ty) := by unfold Sig.kinds; rw [h]; simp
theorem kinds_some {s : Sig} {ls : List String} (h : s.rest = some ls) : s.kinds = s.types.map (fun _ => .ty) ++ [.row (s.labels ++ ls)] := by unfold Sig.kinds; rw [h]

/-- Own types can be cut to a list. -/
theorem Heads.list {s : Sig} {K : List Kind} {r : Ty} {own : Nat → Ty} (hr : r.WF K (.row [])) (h : Heads s K r own) :
    ∃ L, WFs K L s.kinds ∧ (∀ i, i < s.kinds.length → ownL L i = own i) ∧ Heads s K r (ownL L) := by
  have hget : ∀ i, i < s.kinds.length → ownL ((List.range s.kinds.length).map own) i = own i := fun i hi => by
    unfold ownL; simp [List.getD_eq_getElem?_getD, hi]
  have hlen : s.types.length ≤ s.kinds.length := by unfold Sig.kinds; simp
  refine ⟨_, .of_get (by simp) fun i κ hκ => ?_, hget, fun i l hl => ?_, fun ls hls => ⟨(h.2 ls hls).1, ?_, (h.2 ls hls).2.2⟩⟩
  · have hi := (List.getElem?_eq_some_iff.mp hκ).1
    show (ownL _ i).WF K κ
    rw [hget i hi]
    by_cases hi' : i < s.types.length
    · rw [kinds_types hi'] at hκ; cases hκ
      exact (WF_look hr (h.1 i _ (List.getElem?_eq_getElem hi'))).2.1
    · cases e : s.rest with
      | none => rw [kinds_none e] at hi; simp at hi; omega
      | some ls =>
        rw [kinds_some e] at hκ hi
        have : i = s.types.length := by simp at hi; omega
        subst this
        rw [List.getElem?_append_right (by simp)] at hκ
        simp at hκ; subst hκ
        rw [(h.2 ls e).2.1]; exact (h.2 ls e).2.2
  · rw [hget i (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hl).1 hlen)]; exact h.1 i l hl
  · rw [hget _ (by rw [kinds_some hls]; simp)]; exact (h.2 ls hls).2.1

section
variable {n : Nat} {U : Unks} {K : List Kind}

def headsA (s : Sig) (hs : s.WF) (r : Ty) (hr : PWF U K r (.row [])) (hl : ∀ i ∈ r.unks, i < n) :
    Ask n U (ListShape K s.kinds) fun θ g => ∃ L, WFs K L s.kinds ∧ Heads s K (r.fillIn θ) (ownL L) ∧ g = encL L :=
  match hrest : s.rest with
  | none => (typesA (K := K) (ks := s.kinds) (k₁ := []) (k₂ := []) s.types [] r [] [] (by rw [kinds_none hrest]; simp) hr hl trivial trivial).congr fun θ g _ => by
      rw [kinds_none hrest]
      simp only [List.map_nil, List.nil_append, List.append_nil]
      exact exists_congr fun L => and_congr Iff.rfl ⟨fun ⟨h, e⟩ => ⟨⟨h, fun ls h => by rw [hrest] at h; cases h⟩, e⟩, fun ⟨h, e⟩ => ⟨h.1, e⟩⟩
  | some ls =>
    Ask.congr (P := fun θ g => ∃ ρ : Ty, ρ.WF K (.row (s.labels ++ ls)) ∧ ((∀ l ∈ s.labels, ((r.fillIn θ).look l).isSome) ∧ ρ = (r.fillIn θ).without s.labels) ∧
        ∃ L, WFs K L (s.types.map fun _ => .ty) ∧ (∀ i l, s.types[i]? = some l → (r.fillIn θ).look l = some (.typ (ownL L i))) ∧ g = encL (L ++ [ρ]))
      (fun θ g _ => by
        rw [kinds_some hrest]
        constructor
        · rintro ⟨ρ, hρ, ⟨h₁, h₂⟩, L, hL, h₃, e⟩
          have hlen : L.length = s.types.length := by rw [hL.length]; simp
          refine ⟨_, hL.append (L' := [ρ]) (ks' := [.row (s.labels ++ ls)]) ⟨hρ, trivial⟩, ⟨fun i l hi => ?_, fun ls' hls' => ⟨h₁, ?_, ?_⟩⟩, e⟩
          · rw [ownL_left (by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hi).1)]; exact h₃ i l hi
          · rw [← hlen, ownL_last]; exact h₂
          · rw [hrest] at hls'; cases hls'; rw [← h₂]; exact hρ
        · rintro ⟨L, hL, h, e⟩
          have h₂ := h.2 ls hrest
          have hlen := hL.length
          simp at hlen
          obtain ⟨L₀, ρ, rfl⟩ : ∃ L₀ ρ, L = L₀ ++ [ρ] := ⟨L.dropLast, L.getLast (by intro h; rw [h] at hlen; simp at hlen), (List.dropLast_concat_getLast _).symm⟩
          have hlen' : L₀.length = s.types.length := by simpa using hlen
          have e₂ := h₂.2.1
          rw [← hlen', ownL_last] at e₂
          refine ⟨ρ, by rw [e₂]; exact h₂.2.2, ⟨h₂.1, e₂⟩, L₀, .of_get (by simpa using hlen') fun i κ hκ => ?_, fun i l hi => ?_, e⟩
          · have hi := (List.getElem?_eq_some_iff.mp hκ).1
            have := hL.get (i := i) (κ := κ) (by rw [List.getElem?_append_left hi]; exact hκ)
            show (ownL L₀ i).WF K κ
            rw [← ownL_left (L' := [ρ]) (by rw [hlen']; simpa using hi)]
            exact this
          · rw [← ownL_left (L' := [ρ]) (by rw [hlen']; exact (List.getElem?_eq_some_iff.mp hi).1)]; exact h.1 i l hi) <|
    AskT.next (P₂ := fun θ ρ g => ∃ L, WFs K L (s.types.map fun _ => .ty) ∧ (∀ i l, s.types[i]? = some l → (r.fillIn θ).look l = some (.typ (ownL L i))) ∧ g = encL (L ++ [ρ]))
      (stripA (K := K) (s.labels ++ ls) s.labels [] r hs hr hl) (fun ρ θ θ₂ g he h => by dsimp only; rw [← fill_low hl he]; exact h) fun n' U' S ρ _ hS hρ hlρ =>
    (typesA (K := K) (ks := s.kinds) (k₁ := []) (k₂ := [.row (s.labels ++ ls)]) s.types [] (r.fillIn S) [] [ρ] (by rw [kinds_some hrest]; simp) (sub_PWF hS hr hl) (sub_low hS hl)
      trivial ⟨.of hρ hlρ, trivial⟩).congr fun θ g _ => by
        rw [Ans.fill_after (n' := n') (fun i hi => (hS i hi).1) θ hr hl]; simp

/-- A question whose answer is a list of types, and what to do next -/
def Ask.list {O : Shape} {ks : List Kind} {Q : (Nat → Ty) → List Ty → Prop} {P₂ : (Nat → Ty) → List Ty → Den → Prop}
    (a : Ask n U (ListShape K ks) fun θ g => ∃ L, WFs K L ks ∧ Q θ L ∧ g = encL L) (hl : ∀ L, Local n fun θ => P₂ θ L)
    (k : ∀ n' U' S L, n ≤ n' → IsSub n U n' U' S → Pats n' U' K L ks → Ask n' U' O fun θ' => P₂ (Principal.after n U S θ') (L.map (fillIn θ'))) :
    Ask n U O fun θ g => ∃ L, WFs K L ks ∧ Q θ L ∧ P₂ θ L g :=
  Option.bind a fun a =>
    Ask.congr (P := fun θ g => ∃ d : Den, (∃ L, WFs K L ks ∧ Q θ L ∧ d = encL L) ∧ P₂ θ (decL d) g)
      (fun _ _ _ => ⟨fun ⟨_, ⟨L, h, hq, e⟩, h'⟩ => ⟨L, h, hq, by rw [e, dec_enc] at h'; exact h'⟩, fun ⟨L, h, hq, h'⟩ => ⟨_, ⟨L, h, hq, rfl⟩, by rw [dec_enc]; exact h'⟩⟩) <|
    .after (P₂ := fun θ d g => P₂ θ (decL d) g) (fun d => hl _) a fun n' U' S d hn hS hd _ =>
      have e : d = encL (decL d) ∧ Pats n' U' K (decL d) ks := by obtain ⟨L, rfl, h⟩ := hd; rw [dec_enc]; exact ⟨rfl, h⟩
      (k n' U' S (decL d) hn hS e.2).congr fun θ g _ => by rw [e.1, encL_fill, dec_enc, dec_enc]

theorem ownL_append (L L' : List Ty) (i : Nat) : ownL (L ++ L') i = if i < L.length then ownL L i else ownL L' (i - L.length) := by
  unfold ownL; simp only [List.getD_eq_getElem?_getD]
  split
  · next h => rw [List.getElem?_append_left h]
  · next h => rw [List.getElem?_append_right (Nat.le_of_not_lt h)]

/-- Only the small abstract types matter for the head of a match. -/
theorem Heads.congr {s : Sig} {r : Ty} {own own' : Nat → Ty} (h : ∀ i, i < s.kinds.length → own i = own' i) (hh : Heads s K r own) : Heads s K r own' := by
  have hlen : s.types.length ≤ s.kinds.length := by unfold Sig.kinds; simp
  refine ⟨fun i l hl => ?_, fun ls hls => ?_⟩
  · rw [← h i (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hl).1 hlen)]; exact hh.1 i l hl
  · rw [← h _ (by rw [kinds_some hls]; simp)]; exact hh.2 ls hls

/-- Matching a signature, without its functor fields. Its type constructors are known: `C`. -/
def matchSig (s : Sig) (hs : s.WF) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) (r : Ty) (hr : PWF U K r (.row [])) (hl : ∀ i ∈ r.unks, i < n)
    {ck : List Kind} (C : List Ty) (hC : Pats n U K C ck) :
    Ask n U (ListShape K (s.kinds ++ ck)) fun θ g => ∃ L, WFs K L (s.kinds ++ ck) ∧
      (s.Match K (envOf (Γ.fillIn θ)) (.rcd (r.fillIn θ)) (ownL L) ∧ L.drop s.kinds.length = C.map (fillIn θ)) ∧ g = encL L :=
  Ask.congr (P := fun θ g => ∃ L, WFs K L s.kinds ∧ Heads s K (r.fillIn θ) (ownL L) ∧ s.fields.Fits K (envOf (Γ.fillIn θ)) (ownL (L ++ C.map (fillIn θ))) (r.fillIn θ) ∧
      EndsM K Γ s.fields s.labels r θ ∧ g = encL (L ++ C.map (fillIn θ)))
    (fun θ g hθ => by
      constructor
      · rintro ⟨L, hL, h₁, h₂, h₃, e⟩
        refine ⟨_, hL.append (hC.wf hθ), ⟨Match_iff.mpr ⟨h₁.congr fun i hi => ?_, h₂, (EndsM.iff (h₁.labels h₂)).mp h₃⟩, ?_⟩, e⟩
        · rw [ownL_append, ite_eq_left (by rw [hL.length]; exact hi)]
        · rw [← hL.length, List.drop_left]
      · rintro ⟨L, hL, ⟨h₁, h₂⟩, e⟩
        have e₀ : L = L.take s.kinds.length ++ C.map (fillIn θ) := by rw [← h₂]; exact (List.take_append_drop _ _).symm
        have hlen : (L.take s.kinds.length).length = s.kinds.length := by have := hL.length; simp at this; simp; omega
        have h₁ := Match_iff.mp h₁
        refine ⟨L.take s.kinds.length, .of_get hlen fun i κ hκ => ?_, h₁.1.congr fun i hi => ?_, by rw [← e₀]; exact h₁.2.1, (EndsM.iff (h₁.1.labels h₁.2.1)).mpr h₁.2.2, by rw [← e₀]; exact e⟩
        · have hi := (List.getElem?_eq_some_iff.mp hκ).1
          have := hL.get (i := i) (κ := κ) (by rw [List.getElem?_append_left hi]; exact hκ)
          have e₁ : ownL L i = ownL (L.take s.kinds.length) i := by rw [e₀, ownL_append, ite_eq_left (by rw [hlen]; exact hi), ← e₀]
          show (ownL (L.take s.kinds.length) i).WF K κ
          rw [← e₁]; exact this
        · rw [e₀, ownL_append, ite_eq_left (by rw [hlen]; exact hi), ← e₀]) <|
  .list (P₂ := fun θ L g => s.fields.Fits K (envOf (Γ.fillIn θ)) (ownL (L ++ C.map (fillIn θ))) (r.fillIn θ) ∧ EndsM K Γ s.fields s.labels r θ ∧ g = encL (L ++ C.map (fillIn θ))) (headsA s hs r hr hl)
    (fun L θ θ₂ g he ⟨h, h', h''⟩ => by dsimp only; rw [← Den.fill_low he hΓl, ← fill_low hl he, ← hC.local he]; exact ⟨h, h'.low hΓl hl he, h''⟩) fun n₁ U₁ S₁ L _ hS hL =>
  have hLC : Pats n₁ U₁ K (L ++ C.map (fillIn S₁)) (s.kinds ++ ck) := hL.append (hC.sub hS)
  Ask.congr (P := fun θ g => FitsM K (Γ.fillIn S₁) (ownL (L ++ C.map (fillIn S₁))) s.fields (r.fillIn S₁) θ ∧ EndsM K (Γ.fillIn S₁) s.fields s.labels (r.fillIn S₁) θ ∧ g = encL ((L ++ C.map (fillIn S₁)).map (fillIn θ)))
    (fun θ g _ => by
      rw [EndsM.after hS hΓ hΓl s.fields s.labels hr hl θ]
      unfold FitsM
      rw [Den.fill_after hS θ hΓ hΓl, Ans.fill_after (n' := n₁) (fun i hi => (hS i hi).1) θ hr hl, ← ownL_map, List.map_append, hC.after hS]) <|
  .check (fitsA s.fields _ _ _ (Den.sub_PW hS hΓ hΓl) (Den.sub_low hS hΓl) hLC.own (sub_PWF hS hr hl) (sub_low hS hl))
    (fun θ θ₂ g he ⟨h', h⟩ => ⟨h'.low (Den.sub_low hS hΓl) (sub_low hS hl) he, by rw [h]; exact congrArg encL (hLC.local he)⟩) fun n₂ U₂ S₂ _ hS₂ =>
  have hΓ' := Den.sub_PW hS hΓ hΓl; have hΓl' := Den.sub_low hS hΓl; have hr' := sub_PWF hS hr hl; have hl' := sub_low hS hl
  have hLC₂ := hLC.sub hS₂
  Ask.congr (P := fun θ g => EndsM K ((Γ.fillIn S₁).fillIn S₂) s.fields s.labels ((r.fillIn S₁).fillIn S₂) θ ∧ g = encL (((L ++ C.map (fillIn S₁)).map (fillIn S₂)).map (fillIn θ)))
    (fun θ g _ => by rw [EndsM.after hS₂ hΓ' hΓl' s.fields s.labels hr' hl' θ, hLC.after hS₂]) <|
  .check (endsA s.fields s.labels _ _ (Den.sub_PW hS₂ hΓ' hΓl') (Den.sub_low hS₂ hΓl') (sub_PWF hS₂ hr' hl') (sub_low hS₂ hl'))
    (fun θ θ₂ g he h => by rw [h]; exact congrArg encL (hLC₂.local he)) fun n₃ U₃ S₃ _ hS₃ =>
  .pure (encL (((L ++ C.map (fillIn S₁)).map (fillIn S₂)).map (fillIn S₃))) ⟨_, rfl, hLC₂.sub hS₃⟩ (hLC₂.sub hS₃).low fun θ g _ => by rw [encL_fill, hLC₂.after hS₃]

end

/-! ## Modules -/

theorem bigOf_fill (θ : Nat → Ty) (d : Den) : (d.fillIn θ).bigOf = d.bigOf.fillIn θ := by cases d <;> rfl

theorem IsMod.big {d : Den} {r : Ty} {b : Den} (h : d.IsMod r b) : b = d.bigOf := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ <;> rfl

theorem mkMod_fill (θ : Nat → Ty) (r : Ty) (b : Den) : (mkMod r b).fillIn θ = mkMod (r.fillIn θ) (b.fillIn θ) := by cases b <;> rfl

section
variable {n : Nat} {U : Unks} {K : List Kind}

theorem mkMod_PW {r : Ty} {b : Den} (h : PWF U K r (.row b.labels)) (hb : b.PW U K) : (mkMod r b).PW U K := by
  cases b <;> first | exact h | exact ⟨h, hb⟩

theorem mkMod_low {r : Ty} {b : Den} (h : ∀ i ∈ r.unks, i < n) (hb : b.Low n) : (mkMod r b).Low n := by
  cases b <;> first | exact h | exact ⟨h, hb⟩

theorem bigOf_PW {d : Den} (h : d.PW U K) : d.bigOf.PW U K := by cases d <;> first | trivial | exact h.2
theorem bigOf_low {d : Den} (h : d.Low n) : d.bigOf.Low n := by cases d <;> first | trivial | exact h.2

def _root_.OneML.Principal.Den.isNil : Den → Bool
  | .nil => true
  | _ => false

/-- `d` must be a module, with small fields of kind `ls`. -/
def modA (ls : List String) (d : Den) (hd : d.PW U K) (hl : d.Low n) : AskT n U K (.row ls) fun θ r => (d.fillIn θ).IsMod r (d.fillIn θ).bigOf :=
  match d, hd, hl with
  | .sm t, hd, hl =>
    Ask.congr (P := fun θ g => ∃ a b : Ty, a.WF K (.row ls) ∧ b.WF K .ty ∧ t.fillIn θ = .rcd a ∧ g = .sm a)
      (fun θ g _ => ⟨fun ⟨a, _, ha, _, h, e⟩ => ⟨a, e, ha, .inl ⟨by simp only [Den.fillIn, h], rfl⟩⟩, fun ⟨a, e, ha, h⟩ => ⟨a, .int, ha, trivial, (by
        rcases h with ⟨h, _⟩ | ⟨h, _⟩
        · exact Den.sm.inj h
        · cases h), e⟩⟩) <|
    .expect (P₂ := fun _ a _ g => g = .sm a) K K .ty (.row ls) .ty t (fun a _ => .rcd a) (fun a _ => .rcd a) hd hl (fun _ _ _ h _ => h.mono_row (by simp)) (fun _ _ _ h => .inl h) (fun _ _ _ => rfl)
      (fun _ _ _ _ _ _ h => h) fun n' U' S a b _ _ ha _ hla _ => .pure (.sm a) ⟨a, rfl, ha⟩ hla fun _ _ _ => Iff.rfl
  | .mod r b, hd, hl =>
    if hb : b.isNil then .no fun θ _ t _ h => by
      cases b with
      | nil => rcases h with ⟨h, _⟩ | ⟨_, h⟩
               · cases h
               · exact h rfl
      | _ => cases hb
    else
    Ask.congr (P := fun θ g => ∃ a c : Ty, a.WF K (.row ls) ∧ c.WF K .ty ∧ r.fillIn θ = a ∧ g = .sm a)
      (fun θ g _ => ⟨fun ⟨a, _, ha, _, h, e⟩ => ⟨a, e, ha, .inr ⟨by simp only [Den.fillIn, h]; rfl, by cases b <;> first | exact absurd rfl hb | (intro h; cases h)⟩⟩, fun ⟨a, e, ha, h⟩ => ⟨a, .int, ha, trivial, (by
        rcases h with ⟨h, _⟩ | ⟨h, _⟩
        · cases h
        · exact (Den.mod.inj h).1), e⟩⟩) <|
    .expect (P₂ := fun _ a _ g => g = .sm a) K K (.row []) (.row ls) .ty r (fun a _ => a) (fun a _ => a) (hd.1.mono_row (by simp)) hl.1 (fun _ _ _ h _ => h.mono_row (by simp)) (fun _ _ _ h => .inl h) (fun _ _ _ => rfl)
      (fun _ _ _ _ _ _ h => h) fun n' U' S a c _ _ ha _ hla _ => .pure (.sm a) ⟨a, rfl, ha⟩ hla fun _ _ _ => Iff.rfl
  | .tc _ _, _, _ | .fct _ _ _, _, _ | .poly _ _ _, _, _ | .nil, _, _ | .tail _, _, _ | .bind _ _, _, _ | .field _ _ _, _, _ => .no fun θ _ t _ h => by
      rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h

end

end OneML.Principal
