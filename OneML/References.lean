import OneML.FunctorsLarge

/-!
# References (`docs/inference.md`)

`ref e` makes a new cell and gives the record `{get; set}` of the functions that read and write it. Here programs run with a store: `run`. `run_safe` shows that
typable programs do not go wrong. `let` gives many types only to values, which make no cells; without this restriction the claim is false.

Sealing does nothing at run time. So, for the values of a run, every abstract type is replaced by the type it stands for, and values are typed without abstract types
(`Has`). A cell has a fixed small type, so the types of the cells are just a list.
-/

namespace OneML.Principal.Store

open Ty

/-! ## Running -/

inductive V where
  | int
  | bool
  | tyv
  | clo (env : List V) (e : ExpF)
  | rnil
  | rcons (l : String) (v r : V)
  /-- the function that reads cell `i` -/
  | rd (i : Nat)
  /-- the function that writes cell `i` -/
  | wr (i : Nat)

namespace V

def look (l : String) : V → Option V
  | rcons l' v r => if l = l' then some v else look l r
  | _ => none

def remove (l : String) : V → V
  | rcons l' v r => if l = l' then remove l r else rcons l' v (remove l r)
  | r => r

def isRec : V → Bool
  | rnil => true
  | rcons _ _ r => r.isRec
  | _ => false

end V

/-- A value and the store, or a run that went wrong, or that needs more steps -/
inductive R where
  | val (v : V) (σ : List V)
  | wrong
  | more

def R.then (r : R) (k : V → List V → R) : R :=
  match r with
  | .val v σ => k v σ
  | .wrong => .wrong
  | .more => .more

def run : Nat → List V → List V → ExpF → R
  | 0, _, _, _ => .more
  | n + 1, env, σ, e =>
    match e with
    | .var x => match env[x]? with | some v => .val v σ | none => .wrong
    | .int => .val .int σ
    | .bool => .val .bool σ
    | .lam e | .fn _ e => .val (.clo env e) σ
    | .app f a => (run n env σ f).then fun u σ => (run n env σ a).then fun v σ =>
      match u with
      | .clo env' b => run n (v :: env') σ b
      | .rd i => match σ[i]? with | some w => .val w σ | none => .wrong
      | .wr i => if i < σ.length then .val .rnil (σ.set i v) else .wrong
      | _ => .wrong
    | .emp => .val .rnil σ
    | .ext e l e' | .extP e l e' => (run n env σ e).then fun u σ => (run n env σ e').then fun v σ => if u.isRec then .val (.rcons l v u) σ else .wrong
    | .drop e l => (run n env σ e).then fun u σ => if u.isRec then .val (u.remove l) σ else .wrong
    | .dot e l => (run n env σ e).then fun u σ => match u.look l with | some w => .val w σ | none => .wrong
    | .typ _ | .tcon _ _ => .val .tyv σ
    | .seal e _ => run n env σ e
    | .let_ e e' => (run n env σ e).then fun v σ => run n (v :: env) σ e'
    | .ref e => (run n env σ e).then fun v σ => .val (.rcons "get" (.rd σ.length) (.rcons "set" (.wr σ.length) .rnil)) (σ ++ [v])
    | .low e => run n env σ e
    | .any _ | .anyV _ _ => .more

/-- What a syntactic value stands for: no steps and no store -/
def value (env : List V) : ExpF → Option V
  | .var x => env[x]?
  | .int => some .int
  | .bool => some .bool
  | .lam e | .fn _ e => some (.clo env e)
  | .emp => some .rnil
  | .typ _ | .tcon _ _ => some .tyv
  | .ext e l e' | .extP e l e' => (value env e).bind fun u => (value env e').bind fun v => if u.isRec then some (.rcons l v u) else none
  | .drop e l => (value env e).bind fun u => if u.isRec then some (u.remove l) else none
  | .dot e l => (value env e).bind fun u => u.look l
  | .low e => value env e
  | _ => none

theorem run_value {env σ : List V} : ∀ {e : ExpF} {v : V} (n : Nat), e.isValue → value env e = some v → run n env σ e = .more ∨ run n env σ e = .val v σ
  | _, _, 0, _, _ => .inl rfl
  | .var x, v, n + 1, _, h => .inr (by simp only [value] at h; simp only [run, h])
  | .int, v, n + 1, _, h | .bool, v, n + 1, _, h | .lam _, v, n + 1, _, h | .fn _ _, v, n + 1, _, h | .emp, v, n + 1, _, h | .typ _, v, n + 1, _, h | .tcon _ _, v, n + 1, _, h => by
    simp only [value, Option.some.injEq] at h; subst h; exact .inr rfl
  | .low e, v, n + 1, hv, h => run_value (e := e) n hv h
  | .ext e l e', v, n + 1, hv, h | .extP e l e', v, n + 1, hv, h => by
    simp only [ExpF.isValue, Bool.and_eq_true] at hv
    simp only [value, Option.bind_eq_some_iff] at h
    obtain ⟨u, h₁, w, h₂, h₃⟩ := h
    split at h₃ <;> cases h₃
    next hr =>
    rcases run_value (σ := σ) n hv.1 h₁ with h | h
    · exact .inl (by simp only [run, h, R.then])
    · rcases run_value (σ := σ) n hv.2 h₂ with h' | h'
      · exact .inl (by simp only [run, h, h', R.then])
      · exact .inr (by simp only [run, h, h', R.then, hr, ite_true])
  | .drop e l, v, n + 1, hv, h => by
    simp only [value, Option.bind_eq_some_iff] at h
    obtain ⟨u, h₁, h₃⟩ := h
    split at h₃ <;> cases h₃
    next hr =>
    rcases run_value (e := e) (σ := σ) n hv h₁ with h | h
    · exact .inl (by simp only [run, h, R.then])
    · exact .inr (by simp only [run, h, R.then, hr, ite_true])
  | .dot e l, v, n + 1, hv, h => by
    simp only [value, Option.bind_eq_some_iff] at h
    obtain ⟨u, h₁, h₃⟩ := h
    rcases run_value (e := e) (σ := σ) n hv h₁ with h | h
    · exact .inl (by simp only [run, h, R.then])
    · exact .inr (by simp only [run, h, R.then, h₃])

/-! ## Fewer fields -/

/-- `Sub t t'`: `t'` forgets fields of `t`, in records and in results. -/
inductive Sub : Ty → Ty → Prop where
  | refl (t : Ty) : Sub t t
  | arr {a b b' : Ty} (h : Sub b b') : Sub (.arr a b) (.arr a b')
  | rcd {r r' : Ty} (g : String → Ty) (h : ∀ l u, r'.look l = some u → r.look l = some (g l)) (h' : ∀ l u, r'.look l = some u → Sub (g l) u) : Sub (.rcd r) (.rcd r')

/-- The same for rows -/
def SubRow (r r' : Ty) : Prop := ∀ l u, r'.look l = some u → ∃ u₀, r.look l = some u₀ ∧ Sub u₀ u

theorem SubRow.sub {r r' : Ty} (h : SubRow r r') : Sub (.rcd r) (.rcd r') := by
  refine .rcd (fun l => (r.look l).getD .int) (fun l u hu => ?_) fun l u hu => ?_
  · obtain ⟨u₀, h₁, _⟩ := h l u hu; rw [h₁]; rfl
  · obtain ⟨u₀, h₁, h₂⟩ := h l u hu; rw [h₁]; exact h₂

theorem SubRow.insert {r r' : Ty} {l : String} {u u₀ : Ty} (h : SubRow r r') (hn : r'.look l = none) (h₁ : r.look l = some u₀) (h₂ : Sub u₀ u) : SubRow r (r'.insert l u) := by
  intro l' u' h'
  by_cases e : l' = l
  · subst e; rw [look_insert hn] at h'; cases h'; exact ⟨u₀, h₁, h₂⟩
  · rw [look_insert_ne e] at h'; exact h l' u' h'

/-! ## Written types have one meaning -/

section
variable {K : List Kind} {Γ : Den}

theorem RestIs_one {x : Nat} {ls : List String} {t t' : Ty} : RestIs K (envOf Γ) x ls t → RestIs K (envOf Γ) x ls t' → t = t'
  | ⟨_, S, C, u, h₁, h₂, _, e⟩, ⟨_, S', C', u', h₁', h₂', _, e'⟩ => by
    have := envOf_get h₁ h₂; rw [envOf_get h₁' h₂'] at this; cases this; rw [e, e']

theorem Is_one {own : Nat → Ty} : ∀ (w : WTy) {t t' : Ty} {N : List Kind} {p : Option Nat}, w.Is K (envOf Γ) own t N p → w.Is K (envOf Γ) own t' N p → t = t'
  | .int, _, _, _, _, h, h' | .bool, _, _, _, _, h, h' | .own _, _, _, _, _, h, h' | .nil, _, _, _, _, h, h' | .bv _ _, _, _, _, _, h, h' => h.trans h'.symm
  | .same _ _, _, _, _, _, h, h' => RestIs_one h h'
  | .ownA _ a, _, _, _, _, ⟨_, e, _, _, h₁⟩, ⟨_, e', _, _, h₁'⟩ => by rw [e, e', Is_one a h₁ h₁']
  | .pathA _ ls a, _, _, _, _, ⟨S, C, m, b, u, h₁, h₂, e, _, _, h₃⟩, ⟨S', C', m', b', u', h₁', h₂', e', _, _, h₃'⟩ => by
    have := envOf_con h₁ h₂; rw [envOf_con h₁' h₂'] at this; cases this
    rw [e, e', Is_one a h₃ h₃']
  | .path _ ls, _, _, _, _, ⟨S, C, u, h₁, h₂, h₃⟩, ⟨S', C', u', h₁', h₂', h₃'⟩ => by
    have := envOf_get h₁ h₂; rw [envOf_get h₁' h₂'] at this; cases this
    rw [h₃] at h₃'; cases h₃'; rfl
  | .arr a b, _, _, _, _, ⟨_, _, e, h₁, h₂⟩, ⟨_, _, e', h₁', h₂'⟩ => by rw [e, e', Is_one a h₁ h₁', Is_one b h₂ h₂']
  | .typ a, _, _, _, _, ⟨_, e, h₁⟩, ⟨_, e', h₁'⟩ => by rw [e, e', Is_one a h₁ h₁']
  | .rcd a, _, _, _, _, ⟨_, e, h₁⟩, ⟨_, e', h₁'⟩ => by rw [e, e', Is_one a h₁ h₁']
  | .cons _ a r, _, _, _, _, ⟨_, _, e, h₁, h₂⟩, ⟨_, _, e', h₁', h₂'⟩ => by rw [e, e', Is_one a h₁ h₁', Is_one r h₂ h₂']

theorem Row_one {own : Nat → Ty} {tail : Ty} : ∀ (w : WTy) {t t' : Ty} {N : List Kind}, w.Row K (envOf Γ) own tail t N → w.Row K (envOf Γ) own tail t' N → t = t'
  | .cons _ a r, _, _, _, ⟨_, _, e, h₁, h₂⟩, ⟨_, _, e', h₁', h₂'⟩ => by rw [e, e', Is_one a h₁ h₁', Row_one r h₂ h₂']
  | .same _ _, _, _, _, h, h' => RestIs_one h.2 h'.2
  | .int, _, _, _, h, h' | .bool, _, _, _, h, h' | .own _, _, _, _, h, h' | .path _ _, _, _, _, h, h' | .arr _ _, _, _, _, h, h' | .typ _, _, _, _, h, h' | .rcd _, _, _, _, h, h'
  | .nil, _, _, _, h, h' | .ownA _ _, _, _, _, h, h' | .pathA _ _ _, _, _, _, h, h' | .bv _ _, _, _, _, h, h' => h.trans h'.symm

theorem Self_one {s : SigF} {p p' β : Den} (h : SelfF s K Γ p β) (h' : SelfF s K Γ p' β) : p = p' := by
  obtain ⟨r, ⟨r₀, h₁, e⟩, h₂, _⟩ := h
  obtain ⟨r', ⟨r₀', h₁', e'⟩, h₂', _⟩ := h'
  cases e; cases e'
  rw [Row_one _ h₁ h₁'] at h₂
  rcases h₂ with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ <;> rcases h₂' with ⟨rfl, hn'⟩ | ⟨rfl, hn'⟩ <;> first | rfl | exact absurd hn hn' | exact absurd hn' hn

theorem ends_sub {x : Nat} {ls ls₀ : List String} {t t' : Ty} (he : (WTy.same x ls).Ends K (envOf Γ) ls₀ t) (h : RestIs K (envOf Γ) x ls t') : SubRow t t' := by
  rw [← RestIs_one (he x ls rfl).2 h]
  intro l u hu; rw [look_without] at hu; split at hu
  · cases hu
  · exact ⟨u, hu, .refl _⟩

/-- A type that fits a written type has the fields of what is written. -/
theorem Fits_sub {ps : List Kind} (hΓ : Γ.WF ps) {own : Nat → Ty} : ∀ (w : WTy) {t t' : Ty}, w.Fits K (envOf Γ) own t → w.Is K (envOf Γ) own t' →
    (t'.WF ps .ty → Sub t t') ∧ ∀ ls₀, w.Ends K (envOf Γ) ls₀ t → ∀ ls, t'.WF ps (.row ls) → SubRow t t'
  | .arr a b, _, _, ⟨_, _, e, h₁, h₂⟩, ⟨_, _, e', h₁', h₂'⟩ => by
    subst e e'
    exact ⟨fun hw => by rw [Is_one a h₁ h₁']; exact .arr ((Fits_sub hΓ b h₂ h₂').1 hw.2), fun _ _ _ h => h.elim⟩
  | .rcd r, _, _, ⟨_, e, h₁, h₂⟩, ⟨t₁, e', h₁'⟩ => by
    subst e e'; exact ⟨fun hw => ((Fits_sub hΓ r h₁ h₁').2 _ h₂ [] hw).sub, fun _ _ _ h => h.elim⟩
  | .nil, _, _, _, h => by
    rw [show _ = Ty.nil from h]; exact ⟨fun hw => hw.elim, fun _ _ _ _ l u hu => by cases hu⟩
  | .same x ls, t, t', _, h => by
    refine ⟨fun hw => ?_, fun ls₀ he _ _ => ends_sub he h⟩
    -- a row is not a type
    obtain ⟨hn, _, _, r, h₁, h₂, h₃, e⟩ := h
    obtain ⟨E, h₄, h₅⟩ := Option.bind_eq_some_iff.mp (envOf_get h₁ h₂)
    have hr : r.WF ps (.row []) := Den.view_WF (Den.get_WF hΓ h₄) h₅
    rw [e] at hw; exact (not_both hw (WF_without ls hn hr h₃)).elim
  | .cons l a r, t, _, ⟨⟨t₁, h₁, h₂⟩, h₃⟩, ⟨t₂, t₃, e, h₂', h₃'⟩ => by
    subst e
    refine ⟨fun hw => ?_, fun ls₀ he ls hw => ?_⟩
    · exfalso; cases t₃ with
      | cons m c r => by_cases h : l < m <;> simp [Ty.insert, h, WF] at hw
      | _ => simp [Ty.insert, WF] at hw
    · have hi := WF_of_insert hw
      exact ((Fits_sub hΓ r h₃ h₃').2 ls₀ he _ hi.2.2).insert (look_of_WF hi.2.2 List.mem_cons_self) h₁ ((Fits_sub hΓ a h₂ h₂').1 hi.2.1)
  | .int, _, _, h, h' => same .int h h'
  | .bool, _, _, h, h' => same .bool h h'
  | .own j, _, _, h, h' => same (.own j) h h'
  | .path x ls, _, _, h, h' => same (.path x ls) h h'
  | .typ a, _, _, h, h' => same (.typ a) h h'
  | .ownA i a, _, _, h, h' => same (.ownA i a) h h'
  | .pathA x ls a, _, _, h, h' => same (.pathA x ls a) h h'
  | .bv m i, _, _, h, h' => same (.bv m i) h h'
where
  same (w : WTy) {t t' : Ty} (h : w.Is K (envOf Γ) own t) (h' : w.Is K (envOf Γ) own t') : (t'.WF ps .ty → Sub t t') ∧ ∀ ls₀, w.Ends K (envOf Γ) ls₀ t → ∀ ls, t'.WF ps (.row ls) → SubRow t t' := by
    rw [Is_one w h h']; exact ⟨fun _ => .refl _, fun _ _ _ _ _ u h => ⟨u, h, .refl _⟩⟩

theorem Row_sub {ps : List Kind} (hΓ : Γ.WF ps) {own : Nat → Ty} {tail : Ty} {t : Ty} (ht : SubRow t tail) : ∀ (w : WTy) {t' : Ty} {ls ls₀ : List String}, w.Fits K (envOf Γ) own t → w.Ends K (envOf Γ) ls₀ t →
    t'.WF ps (.row ls) → w.Row K (envOf Γ) own tail t' → SubRow t t'
  | .same _ _, _, _, _, _, he, _, h => ends_sub he h.2
  | .cons l a r, _, _, _, ⟨⟨t₁, h₁, h₂⟩, h₃⟩, he, hw, ⟨t₂, t₃, e, h₂', h₃'⟩ => by
    subst e
    have hi := WF_of_insert hw
    exact (Row_sub hΓ ht r h₃ he hi.2.2 h₃').insert (look_of_WF hi.2.2 List.mem_cons_self) h₁ ((Fits_sub hΓ a h₂ h₂').1 hi.2.1)
  | .int, _, _, _, _, _, _, h | .bool, _, _, _, _, _, _, h | .own _, _, _, _, _, _, _, h | .path _ _, _, _, _, _, _, _, h | .arr _ _, _, _, _, _, _, _, h | .typ _, _, _, _, _, _, _, h
  | .rcd _, _, _, _, _, _, _, h | .nil, _, _, _, _, _, _, h | .ownA _ _, _, _, _, _, _, _, h | .pathA _ _ _, _, _, _, _, _, _, h | .bv _ _, _, _, _, _, _, _, h => by rw [show _ = tail from h]; exact ht

/-- A module that matches a signature has the fields of the signature, at the types that it gives to the abstract ones. -/
theorem Match_sub {s : Sig} {own : Nat → Ty} {r : Ty} {t : Ty} {ps : List Kind} (hΓ : Γ.WF ps) (h : s.Match K (envOf Γ) (.rcd r) own) (hw : t.WF ps .ty) (ht : s.Self K (envOf Γ) own t) :
    Sub (.rcd r) t := by
  obtain ⟨_, h₀, h₁, h₂, h₃, h₅⟩ := h; cases h₀
  obtain ⟨r₀, h₄, rfl⟩ := ht
  have tail : SubRow r (if s.rest.isSome then own s.types.length else .nil) := by
    cases hr : s.rest with
    | none => exact fun _ _ h => by cases h
    | some ls =>
      simp only [Option.isSome_some, ite_true]; rw [(h₃ ls hr).1]
      intro l u hu; rw [look_without] at hu; split at hu
      · cases hu
      · exact ⟨u, hu, .refl _⟩
  have fields : ∀ (ts : List String) (n : Nat) (ls : List String), (∀ i l, ts[i]? = some l → r.look l = some (.typ (own (n + i)))) →
      (Sig.typeFields own ts n r₀).WF ps (.row ls) → SubRow r (Sig.typeFields own ts n r₀) := by
    intro ts
    induction ts with
    | nil => exact fun n ls _ hw => Row_sub hΓ tail s.fields h₂ h₅ hw h₄
    | cons l ts ih =>
      intro n ls h hw
      have hi := WF_of_insert hw
      exact (ih (n + 1) _ (fun i l' hi => by rw [show n + 1 + i = n + (i + 1) by omega]; exact h (i + 1) l' hi) hi.2.2).insert (look_of_WF hi.2.2 List.mem_cons_self) (h 0 l rfl) (.refl _)
  exact (fields s.types 0 [] (fun i l hi => by rw [Nat.zero_add]; exact h₁ i l hi) hw).sub

end

/-! ## Typing values -/

/-- Functor fields of a module -/
def Big : Den → Prop
  | .nil | .tail _ => True
  | .field _ _ b => Big b
  | _ => False

/-- `Has Ψ [v] d`: the value `v` is what `d` describes, where cell `i` has type `Ψ[i]`. `Has Ψ vs Γ`: the values `vs` are for the names of `Γ`. There are no abstract types. -/
inductive Has (Ψ : List Ty) : List V → Den → Prop where
  | int : Has Ψ [.int] (.sm .int)
  | bool : Has Ψ [.bool] (.sm .bool)
  | typ (v : V) (a : Ty) : Has Ψ [v] (.sm (.typ a))
  | tc (v : V) (m : Nat) (b : Ty) : Has Ψ [v] (.tc m b)
  | lam {vs : List V} {e : ExpF} {Γ : Den} {a b b₀ : Ty} {ms : List Kind} (h : Has Ψ vs Γ) (hΓ : Γ.WF []) (ht : Typing.has e [] (.bind (.sm a) Γ) ms (.sm b₀)) (hb : b₀.WF [] .ty)
      (hs : Sub b₀ b) : Has Ψ [.clo vs e] (.sm (.arr a b))
  | rd {i : Nat} {a b : Ty} (h : Ψ[i]? = some a) (hs : Sub a b) : Has Ψ [.rd i] (.sm (.arr (.rcd .nil) b))
  | wr {i : Nat} {a b : Ty} (h : Ψ[i]? = some a) (hs : Sub (.rcd .nil) b) : Has Ψ [.wr i] (.sm (.arr a b))
  | rcd {v : V} {r : Ty} (g : String → V) (hv : v.isRec) (h : ∀ l t, r.look l = some t → v.look l = some (g l)) (h' : ∀ l t, r.look l = some t → Has Ψ [g l] (.sm t)) :
      Has Ψ [v] (.sm (.rcd r))
  | mod {v : V} {r : Ty} {b : Den} (h : Has Ψ [v] (.sm (.rcd r))) (hb : Big b) (h' : Has Ψ [v] b) : Has Ψ [v] (.mod r b)
  | fct {vs : List V} {s : SigF} {e : ExpF} {Γ : Den} (h : Has Ψ vs Γ) : Has Ψ [.clo vs e] (.fct s e Γ)
  /-- a functor, seen through a signature that it matches -/
  | view {v : V} {s r : SigF} {Γ F p d : Den} {ms : List Kind} {own : Nat → Ty} (h : Has Ψ [v] F) (hF : F.WF []) (hr : r.WF) (hp : SelfF s [] Γ p) (hc : Call Typing F s.kinds p ms d) (hok : r.Ok d.bigOf)
      (hm : Typing.mat r (s.kinds ++ ms) (.bind p Γ) d own) : Has Ψ [v] (.fct s (.any r) Γ)
  | poly {v : V} {vs : List V} {e : ExpF} {Γ a : Den} (h : Has Ψ vs Γ) (hv : e.isValue) (he : value vs e = some v) : Has Ψ [v] (.poly e Γ a)
  /-- a polymorphic value of a signature: it has each of its types -/
  | all {v : V} {n : Nat} {w : WTy} {Γ a : Den} (h : ∀ us : Nat → Ty, (∀ i, i < n → (us i).WF [] .ty) → (∀ i, n ≤ i → us i = .nil) → ∀ t, w.Is [] (envOf Γ) us t → t.WF [] .ty → Has Ψ [v] (.sm t)) :
      Has Ψ [v] (.poly (.anyV n w) Γ a)
  /-- no names; also no functor fields -/
  | nil (vs : List V) : Has Ψ vs .nil
  | tail (vs : List V) (k : Bool) : Has Ψ vs (.tail k)
  | bind {v : V} {vs : List V} {d Γ : Den} (h : Has Ψ [v] d) (h' : Has Ψ vs Γ) : Has Ψ (v :: vs) (.bind d Γ)
  | field {v w : V} {l : String} {d b : Den} (hl : v.look l = some w) (h : Has Ψ [w] d) (h' : Has Ψ [v] b) : Has Ψ [v] (.field l d b)

/-- There may be more cells. -/
theorem Has.more {Ψ Ψ' : List Ty} (hp : Ψ <+: Ψ') {vs : List V} {d : Den} (h : Has Ψ vs d) : Has Ψ' vs d := by
  have get : ∀ {i : Nat} {a : Ty}, Ψ[i]? = some a → Ψ'[i]? = some a := fun {i a} h => by
    obtain ⟨t, rfl⟩ := hp; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  induction h with
  | int => exact .int
  | bool => exact .bool
  | typ v a => exact .typ v a
  | tc v m b => exact .tc v m b
  | lam _ hΓ ht hb hs ih => exact .lam ih hΓ ht hb hs
  | rd h hs => exact .rd (get h) hs
  | wr h hs => exact .wr (get h) hs
  | rcd g hv h _ ih => exact .rcd g hv h ih
  | mod _ hb _ ih ih' => exact .mod ih hb ih'
  | fct _ ih => exact .fct ih
  | view _ hF hr hp hc hok hm ih => exact .view ih hF hr hp hc hok hm
  | poly _ hv he ih => exact .poly ih hv he
  | all _ ih => exact .all ih
  | nil vs => exact .nil vs
  | tail vs k => exact .tail vs k
  | bind _ _ ih ih' => exact .bind ih ih'
  | field hl _ _ ih ih' => exact .field hl ih ih'

theorem Sub.trans {a b c : Ty} (h : Sub a b) (h' : Sub b c) : Sub a c := by
  induction h' generalizing a with
  | refl => exact h
  | arr h₁ ih =>
    cases h with
    | refl => exact .arr h₁
    | arr h => exact .arr (ih h)
  | @rcd r r' g h₁ h₂ ih =>
    cases h with
    | refl => exact .rcd g h₁ h₂
    | rcd g₀ h₃ h₄ => exact .rcd g₀ (fun l u hu => h₃ l _ (h₁ l u hu)) fun l u hu => ih l u hu (h₄ l _ (h₁ l u hu))

theorem Has.sub {Ψ : List Ty} {t t' : Ty} (hs : Sub t t') : ∀ {v : V}, Has Ψ [v] (.sm t) → Has Ψ [v] (.sm t') := by
  induction hs with
  | refl => exact id
  | arr h _ =>
    intro v hv
    cases hv with
    | lam h₁ h₂ h₃ h₄ h₅ => exact .lam h₁ h₂ h₃ h₄ (h₅.trans h)
    | rd h₁ h₂ => exact .rd h₁ (h₂.trans h)
    | wr h₁ h₂ => exact .wr h₁ (h₂.trans h)
  | rcd g h₁ _ ih =>
    intro v hv
    cases hv with
    | rcd g' h₃ h₄ h₅ => exact .rcd g' h₃ (fun l u hu => h₄ l _ (h₁ l u hu)) fun l u hu => ih l u hu (h₅ l _ (h₁ l u hu))

/-! ## Modules -/

section
variable {Ψ : List Ty}

/-- `v` is a module with small fields `r` and others `b`. -/
def Mod (Ψ : List Ty) (v : V) (r : Ty) (b : Den) : Prop :=
  v.isRec ∧ (∀ l t, r.look l = some t → ∃ w, v.look l = some w ∧ Has Ψ [w] (.sm t)) ∧ Big b ∧ Has Ψ [v] b

theorem Mod.rcd {v : V} {r : Ty} {b : Den} (h : Mod Ψ v r b) : Has Ψ [v] (.sm (.rcd r)) := by
  refine .rcd (fun l => (v.look l).getD .int) h.1 (fun l t ht => ?_) fun l t ht => ?_
  · obtain ⟨w, h₁, _⟩ := h.2.1 l t ht; rw [h₁]; rfl
  · obtain ⟨w, h₁, h₂⟩ := h.2.1 l t ht; rw [h₁]; exact h₂

theorem mod_iff {v : V} {d : Den} {r : Ty} {b : Den} (hm : d.IsMod r b) : Has Ψ [v] d ↔ Mod Ψ v r b := by
  have small : ∀ {r : Ty}, Has Ψ [v] (.sm (.rcd r)) → v.isRec ∧ ∀ l t, r.look l = some t → ∃ w, v.look l = some w ∧ Has Ψ [w] (.sm t) := fun h => by
    cases h with | rcd g h₁ h₂ h₃ => exact ⟨h₁, fun l t ht => ⟨_, h₂ l t ht, h₃ l t ht⟩⟩
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
  · exact ⟨fun h => ⟨(small h).1, (small h).2, trivial, .nil _⟩, Mod.rcd⟩
  · refine ⟨fun h => ?_, fun h => .mod h.rcd h.2.2.1 h.2.2.2⟩
    cases h with | mod h₁ hb h₂ => exact ⟨(small h₁).1, (small h₁).2, hb, h₂⟩

theorem big_look {v : V} {l : String} {d : Den} : ∀ {b : Den}, Has Ψ [v] b → b.look l = some d → ∃ w, v.look l = some w ∧ Has Ψ [w] d
  | .field l' c b, .field hl h₁ h₂, h' => by
    by_cases e : l = l'
    · simp only [Den.look, e, ite_true, Option.some.injEq] at h'; subst h' e; exact ⟨_, hl, h₁⟩
    · simp only [Den.look, e, ite_false] at h'; exact big_look h₂ h'
  | .sm _, _, h | .tc _ _, _, h | .mod _ _, _, h | .fct _ _ _, _, h | .poly _ _ _, _, h | .nil, _, h | .tail _, _, h | .bind _ _, _, h => by cases h

theorem big_congr {v v' : V} : ∀ {b : Den}, Big b → (∀ l ∈ b.labels, v'.look l = v.look l) → Has Ψ [v] b → Has Ψ [v'] b
  | .field l c b, hb, h, .field hl h₁ h₂ => .field (by rw [h l List.mem_cons_self]; exact hl) h₁ (big_congr hb (fun l' h' => h l' (List.mem_cons_of_mem _ h')) h₂)
  | .nil, _, _, _ => .nil _
  | .tail _, _, _, _ => .tail _ _

theorem big_without {v : V} {l : String} : ∀ {b : Den}, Big b → Has Ψ [v] b → Big (b.without l) ∧ Has Ψ [v] (b.without l)
  | .field l' c b, hb, .field hl h₁ h₂ => by
    by_cases e : l = l'
    · simp only [Den.without, e, ite_true]; exact ⟨hb, h₂⟩
    · simp only [Den.without, e, ite_false]; have := big_without (l := l) (b := b) hb h₂; exact ⟨this.1, .field hl h₁ this.2⟩
  | .nil, _, _ => ⟨trivial, .nil _⟩
  | .tail _, _, _ => ⟨trivial, .tail _ _⟩

theorem big_others {v : V} (s : SigF) : ∀ {b : Den}, Big b → Has Ψ [v] b → Big (s.others b) ∧ Has Ψ [v] (s.others b)
  | .field l c b, hb, .field hl h₁ h₂ => by
    have ih := big_others s (b := b) hb h₂
    by_cases e : s.names l
    · simp only [SigF.others, e, ite_true]; exact ih
    · simp only [SigF.others, e]; exact ⟨ih.1, .field hl h₁ ih.2⟩
  | .nil, _, _ => ⟨trivial, .tail _ _⟩
  | .tail _, _, _ => ⟨trivial, .tail _ _⟩

theorem get_has {E : Den} : ∀ {Γ : Den} {vs : List V} {x : Nat}, Has Ψ vs Γ → Γ.get x = some E → ∃ v, vs[x]? = some v ∧ Has Ψ [v] E
  | .bind _ _, _, 0, .bind h _, h' => by cases h'; exact ⟨_, rfl, h⟩
  | .bind _ Γ, _, x + 1, .bind _ h, h' => get_has (Γ := Γ) (x := x) h h'
  | .sm _, _, _, _, h | .tc _ _, _, _, _, h | .mod _ _, _, _, _, h | .fct _ _ _, _, _, _, h | .poly _ _ _, _, _, _, h | .nil, _, _, _, h | .tail _, _, _, _, h | .field _ _ _, _, _, _, h => by cases h

theorem look_remove_ne {l l' : String} (h : l' ≠ l) : ∀ r : V, (r.remove l).look l' = r.look l'
  | .rcons m v r => by
    have ih := look_remove_ne h r
    by_cases e : l = m
    · subst e; simp [V.remove, V.look, h, ih]
    · by_cases e' : l' = m <;> simp [V.remove, e, V.look, e', ih]
  | .int | .bool | .tyv | .clo _ _ | .rnil | .rd _ | .wr _ => rfl

theorem isRec_remove {l : String} : ∀ {v : V}, v.isRec → (v.remove l).isRec
  | .rnil, _ => rfl
  | .rcons m v r, h => by
    by_cases e : l = m
    · simp only [V.remove, e, ite_true]; rw [← e]; exact isRec_remove (v := r) h
    · simp only [V.remove, e, ite_false]; exact isRec_remove (v := r) h

theorem Mod.ext {u v : V} {l : String} {a d : Den} {r : Ty} {b : Den} (h : Mod Ψ u r b) (hr : r.look l = none) (hl : l ∉ b.labels) (hv : Has Ψ [v] a)
    (hd : (∃ t, a = .sm t ∧ d.IsMod (r.insert l t) b) ∨ (¬ a.IsSmall ∧ d.IsMod r (.field l a b))) : Has Ψ [.rcons l v u] d := by
  obtain ⟨h₁, h₂, hb, h₃⟩ := h
  have hne : ∀ l', l' ≠ l → (V.rcons l v u).look l' = u.look l' := fun l' e => by simp [V.look, e]
  have h₃ : Has Ψ [.rcons l v u] b := big_congr hb (fun l' h => hne l' fun e => hl (e ▸ h)) h₃
  have old : ∀ l' t, l' ≠ l → r.look l' = some t → ∃ w, (V.rcons l v u).look l' = some w ∧ Has Ψ [w] (.sm t) := fun l' t e h => by rw [hne l' e]; exact h₂ l' t h
  rcases hd with ⟨t, rfl, hd⟩ | ⟨_, hd⟩
  · refine (mod_iff hd).mpr ⟨h₁, fun l' u' h => ?_, hb, h₃⟩
    by_cases e : l' = l
    · subst e; rw [look_insert hr] at h; cases h; exact ⟨v, by simp [V.look], hv⟩
    · rw [look_insert_ne e] at h; exact old l' u' e h
  · exact (mod_iff hd).mpr ⟨h₁, fun l' u' h => old l' u' (fun e => by rw [e, hr] at h; cases h) h, hb, .field (by simp [V.look]) hv h₃⟩

theorem Mod.drop {u : V} {l : String} {d : Den} {r : Ty} {b : Den} (h : Mod Ψ u r b) (hw : r.WF [] (.row b.labels)) (hwb : b.WF [])
    (hd : (∃ t r', r = r'.insert l t ∧ r'.WF [] (.row (l :: b.labels)) ∧ t.WF [] .ty ∧ d.IsMod r' b) ∨ ((b.look l).isSome ∧ d.IsMod r (b.without l))) :
    Has Ψ [u.remove l] d := by
  obtain ⟨h₁, h₂, hb, h₃⟩ := h
  rcases hd with ⟨t, r', rfl, hr, _, hd⟩ | ⟨hl, hd⟩
  · have hn := look_of_WF hr List.mem_cons_self
    refine (mod_iff hd).mpr ⟨isRec_remove h₁, fun l' t' h => ?_, hb, big_congr hb (fun l' h => look_remove_ne (fun e => (WF_of_insert hw).1 (by rw [← e]; exact h)) u) h₃⟩
    have e : l' ≠ l := fun e => by rw [e, hn] at h; cases h
    rw [look_remove_ne e]; exact h₂ l' t' (by rw [look_insert_ne e]; exact h)
  · have hn := look_of_WF hw (Den.mem_labels.mp hl)
    have hb' := big_without (l := l) hb h₃
    refine (mod_iff hd).mpr ⟨isRec_remove h₁, fun l' t' h => ?_, hb'.1, big_congr hb'.1 (fun l' h => look_remove_ne (fun e => ?_) u) hb'.2⟩
    · rw [look_remove_ne fun e => by rw [e, hn] at h; cases h]; exact h₂ l' t' h
    · subst e; exact has_sound.without_self hwb h

theorem Mod.dot {u : V} {l : String} {d : Den} {r : Ty} {b : Den} {P : ExpF → Den → Prop} (h : Mod Ψ u r b)
    (hd : (∃ t, r.look l = some t ∧ d = .sm t) ∨ ∃ E, b.look l = some E ∧ ((∃ e Γ₀ a, E = .poly e Γ₀ a ∧ P e Γ₀) ∨ ((∀ e Γ₀ a, E ≠ .poly e Γ₀ a) ∧ d = E)))
    (use : ∀ e Γ₀ a w, b.look l = some (.poly e Γ₀ a) → Has Ψ [w] (.poly e Γ₀ a) → P e Γ₀ → Has Ψ [w] d) :
    ∃ w, u.look l = some w ∧ Has Ψ [w] d := by
  rcases hd with ⟨t, h₁, rfl⟩ | ⟨E, h₁, h₂⟩
  · exact h.2.1 l t h₁
  · obtain ⟨w, h₃, h₄⟩ := big_look h.2.2.2 h₁
    refine ⟨w, h₃, ?_⟩
    rcases h₂ with ⟨e, Γ₀, a, rfl, h₂⟩ | ⟨_, rfl⟩
    · exact use e Γ₀ a w h₁ h₄ h₂
    · exact h₄

/-- Instances of the fields of a module are types of it. -/
theorem low_has {R : Rel} (hR : R.Le Typing) (use : ∀ {d : Den} {t : Ty} {w : V}, R.has (.low (.var 0)) [] (.bind d .nil) [] (.sm t) → d.WF [] → Has Ψ [w] d → Has Ψ [w] (.sm t))
    {p : Option String → Bool} {r : Ty} {v : V} (hr₀ : ∀ l t, r.look l = some t → ∃ w, v.look l = some w ∧ Has Ψ [w] (.sm t)) : ∀ {b : Den} {ls : List String} {r' : Ty}, b.WF [] → (∀ l ∈ b.labels, l ∉ ls) →
    r.WF [] (.row (b.labels ++ ls)) → LowAt R [] p r b r' → Has Ψ [v] b → ∀ l t, r'.look l = some t → ∃ w, v.look l = some w ∧ Has Ψ [w] (.sm t)
  | .nil, _, _, _, _, _, h, _ | .tail true, _, _, _, _, _, h, _ => by rw [show _ = _ from h]; exact hr₀
  | .tail false, _, _, _, _, _, h, _ => by rw [h.2]; exact hr₀
  | .field l d b, ls, r', hw, hls, hr, h, hb => by
    unfold LowAt at h; split at h
    · obtain ⟨t, r₁, h₁, h₂, rfl⟩ := h
      have hls' : ∀ l' ∈ b.labels, l' ∉ l :: ls := fun l' h' h => (List.mem_cons.mp h).elim (fun e => hw.1 (e ▸ h')) (hls l' (List.mem_cons_of_mem _ h'))
      have hr' : r.WF [] (.row (b.labels ++ l :: ls)) := hr.mono_row fun l' h => by simp only [Den.labels, List.mem_append, List.mem_cons] at h ⊢; rcases h with h | h | h <;> simp [h]
      have h₃ := low_WF hw.2.2 hls' hr' (LowAt_mono hR h₂)
      cases hb with
      | field hl hd hb =>
        intro l' t' h
        by_cases e : l' = l
        · subst e; rw [look_insert (look_of_WF h₃ List.mem_cons_self)] at h; cases h; exact ⟨_, hl, use h₁ hw.2.1 hd⟩
        · rw [look_insert_ne e] at h; exact low_has hR use hr₀ hw.2.2 hls' hr' h₂ hb l' t' h
    · cases hb with
      | field _ _ hb => exact low_has hR use hr₀ hw.2.2 (fun l' h' => hls l' (List.mem_cons_of_mem _ h')) (hr.mono_row fun l' h => List.mem_cons_of_mem _ h) h hb
  | .sm _, _, _, _, _, _, h, _ | .tc _ _, _, _, _, _, _, h, _ | .mod _ _, _, _, _, _, _, h, _ | .fct _ _ _, _, _, _, _, _, h, _ | .poly _ _ _, _, _, _, _, _, h, _ | .bind _ _, _, _, _, _, _, h, _ => h.elim

theorem low_use {R : Rel} (hR : R.Le Typing) (use : ∀ {d : Den} {t : Ty} {w : V}, R.has (.low (.var 0)) [] (.bind d .nil) [] (.sm t) → d.WF [] → Has Ψ [w] d → Has Ψ [w] (.sm t))
    {m : Den} {t : Ty} {u : V} (hwm : m.WF []) (hd : m = .sm t ∨ ∃ r big r', m = .mod r big ∧ LowAt R [] (fun _ => true) r big r' ∧ t = .rcd r') (h₄ : Has Ψ [u] m) : Has Ψ [u] (.sm t) := by
  rcases hd with rfl | ⟨r, big, r', rfl, h₅, rfl⟩
  · exact h₄
  · cases h₄ with
    | mod h₆ hb h₇ =>
      have h₆ := (mod_iff (.inl ⟨rfl, rfl⟩)).mp h₆
      exact (mod_iff (.inl ⟨rfl, rfl⟩)).mpr ⟨h₆.1, low_has hR use h₆.2.1 hwm.2 (ls := []) (by simp) (by rw [List.append_nil]; exact hwm.1) h₅ h₇, trivial, .nil _⟩

/-! ## Values without running -/

theorem typing_iff {e : ExpF} {K : List Kind} {Γ : Den} {ns : List Kind} {d : Den} : Typing.has e K Γ ns d ↔ (Step Typing).has e K Γ ns d := ⟨typing_elim.1 _ _ _ _ _, typing_intro.1 _ _ _ _ _⟩

/-- A value that is used again -/
theorem use_has {e : ExpF} {Γ₀ a d : Den} {v : V} (h : Has Ψ [v] (.poly e Γ₀ a)) (ht : Typing.has e [] Γ₀ [] d)
    (ih : e.isValue → ∀ vs, Has Ψ vs Γ₀ → ∃ v, value vs e = some v ∧ Has Ψ [v] d) : Has Ψ [v] d := by
  cases h with
  | poly h₆ hv he => obtain ⟨v', h₇, h₈⟩ := ih hv _ h₆; rw [he] at h₇; cases h₇; exact h₈
  | all h => obtain ⟨_, us, t, h₁, h₂, rfl, h₃, h₄⟩ := typing_iff.mp ht; exact h us h₁ h₂ t h₃ h₄

/-- What is to be shown of a typing of a value -/
def ValR (Ψ : List Ty) : Rel where
  has e K Γ ns d := Typing.has e K Γ ns d ∧ (K = [] → e.isValue → Γ.WF [] → ∀ vs, Has Ψ vs Γ → ∃ v, value vs e = some v ∧ Has Ψ [v] d)
  mat s K Γ a own := Typing.mat s K Γ a own

theorem valR_le : (ValR Ψ).Le Typing := ⟨fun _ _ _ _ _ h => h.1, fun _ _ _ _ _ h => h⟩

theorem value_step : (Step (ValR Ψ)).Le (ValR Ψ) := by
  refine ⟨fun e K Γ ns d ht => ⟨typing_intro.1 _ _ _ _ _ ((Step_mono valR_le).1 _ _ _ _ _ ht), ?_⟩, fun s K Γ a own h => typing_intro.2 _ _ _ _ _ ((Step_mono valR_le).2 _ _ _ _ _ h)⟩
  rintro rfl hv hΓ vs h
  cases e with
  | var x =>
    obtain ⟨_, E, h₁, h₂⟩ := ht
    obtain ⟨v, h₃, h₄⟩ := get_has h h₁
    refine ⟨v, h₃, ?_⟩
    rcases h₂ with ⟨e, Γ₀, a, rfl, h₅⟩ | ⟨_, rfl⟩
    · exact use_has h₄ h₅.1 fun hv => h₅.2 rfl hv (Den.get_WF hΓ h₁).1
    · exact h₄
  | int => obtain ⟨_, rfl⟩ := ht; exact ⟨_, rfl, .int⟩
  | bool => obtain ⟨_, rfl⟩ := ht; exact ⟨_, rfl, .bool⟩
  | emp => obtain ⟨_, rfl⟩ := ht; exact ⟨_, rfl, (mod_iff (.inl ⟨rfl, rfl⟩)).mpr ⟨rfl, (fun _ _ h => by cases h), trivial, .nil _⟩⟩
  | typ _ => obtain ⟨_, _, rfl, _⟩ := ht; exact ⟨_, rfl, .typ _ _⟩
  | tcon _ _ => obtain ⟨_, _, rfl, _⟩ := ht; exact ⟨_, rfl, .tc _ _ _⟩
  | lam e => obtain ⟨_, a, b, ms, rfl, _, h₁, hb⟩ := ht; exact ⟨_, rfl, .lam h hΓ h₁.1 hb (.refl _)⟩
  | fn s e => obtain ⟨_, rfl, _⟩ := ht; exact ⟨_, rfl, .fct h⟩
  | ext e l e' =>
    simp only [ExpF.isValue, Bool.and_eq_true] at hv
    obtain ⟨_, m, r, big, a, ms, ms', h₁, hm, hwm, hr, hl, h₂, ha, hd⟩ := ht
    obtain ⟨u, h₃, h₄⟩ := h₁.2 rfl hv.1 hΓ _ h
    obtain ⟨v, h₅, h₆⟩ := h₂.2 rfl hv.2 hΓ _ h
    have h₇ := (mod_iff hm).mp h₄
    exact ⟨_, by simp only [value, h₃, h₅, Option.bind_some, h₇.1, ite_true], h₇.ext (look_of_WF hr List.mem_cons_self) hl h₆ hd⟩
  | extP e l e' =>
    simp only [ExpF.isValue, Bool.and_eq_true] at hv
    obtain ⟨_, _, m, r, big, a, ms, h₁, hm, hwm, hr, hl, h₂, hd⟩ := ht
    obtain ⟨u, h₃, h₄⟩ := h₁.2 rfl hv.1 hΓ _ h
    obtain ⟨v, h₅, h₆⟩ := h₂.2 rfl hv.2 hΓ _ h
    have h₇ := (mod_iff hm).mp h₄
    exact ⟨_, by simp only [value, h₃, h₅, Option.bind_some, h₇.1, ite_true], h₇.ext (look_of_WF hr List.mem_cons_self) hl (.poly h hv.2 h₅) (.inr ⟨id, hd⟩)⟩
  | drop e l =>
    obtain ⟨_, m, r, big, ms, h₁, hm, hwm, hd⟩ := ht
    obtain ⟨u, h₃, h₄⟩ := h₁.2 rfl hv hΓ _ h
    have h₇ := (mod_iff hm).mp h₄
    exact ⟨_, by simp only [value, h₃, Option.bind_some, h₇.1, ite_true], h₇.drop (hm.wf.mp hwm).1 (hm.wf.mp hwm).2 hd⟩
  | dot e l =>
    obtain ⟨_, m, r, big, ms, h₁, hm, hwm, hd⟩ := ht
    obtain ⟨u, h₃, h₄⟩ := h₁.2 rfl hv hΓ _ h
    obtain ⟨w, h₅, h₆⟩ := ((mod_iff hm).mp h₄).dot (P := fun e Γ₀ => (ValR Ψ).has e [] Γ₀ [] d) hd fun e Γ₀ a w hl hw ht => use_has hw ht.1 fun hv => ht.2 rfl hv (Den.look_WF (hm.wf.mp hwm).2 hl).1
    exact ⟨w, by simp only [value, h₃, Option.bind_some, h₅], h₆⟩
  | low e =>
    obtain ⟨_, m, ms, t, h₁, hwm, rfl, hd⟩ := ht
    obtain ⟨u, h₃, h₄⟩ := h₁.2 rfl hv hΓ _ h
    refine ⟨u, h₃, ?_⟩
    refine low_use valR_le (fun {d t w} h hd hw => ?_) hwm hd h₄
    obtain ⟨_, h₈, h₉⟩ := h.2 rfl rfl ⟨hd, trivial⟩ [w] (.bind hw (.nil _))
    cases h₈; exact h₉
  | app _ _ | «seal» _ _ | let_ _ _ | any _ | ref _ | anyV _ _ => cases hv

/-- **A syntactic value has all its types**, in every store. -/
theorem value_has (Γ : Den) (e : ExpF) {vs : List V} {ns : List Kind} {d : Den} (hv : e.isValue) (hΓ : Γ.WF []) (h : Has Ψ vs Γ) (ht : Typing.has e [] Γ ns d) :
    ∃ v, value vs e = some v ∧ Has Ψ [v] d := ((typing_le value_step).1 _ _ _ _ _ ht).2 rfl hv hΓ vs h

theorem inst_has {d : Den} {t : Ty} {w : V} (h : Typing.has (.low (.var 0)) [] (.bind d .nil) [] (.sm t)) (hd : d.WF []) (hw : Has Ψ [w] d) : Has Ψ [w] (.sm t) := by
  obtain ⟨_, h₈, h₉⟩ := value_has _ _ (vs := [w]) rfl (show (Den.bind d .nil).WF [] from ⟨hd, trivial⟩) (.bind hw (.nil _)) h
  cases h₈; exact h₉

/-! ## Signatures -/

theorem closed_subst {d : Den} (h : d.WF []) (s : Nat → Ty) : d.subst s = d := Den.subst_id (fun _ h => absurd h (Nat.not_lt_zero _)) h

theorem mat_fits {s : SigF} {K : List Kind} {Γ a : Den} {own : Nat → Ty} (h : Typing.mat s K Γ a own) (ha : a.WF K) : Repl s.kinds K own := fun i k hi =>
  mat_fit h ha i k hi

/-- A parameter, with types for the abstract ones -/
theorem self_at {s : SigF} {Γ p : Den} {own : Nat → Ty} (hs : s.WF) (hΓ : Γ.WF []) (ho : Repl s.kinds [] own) {β : Den} (hβ : β.WF []) (h : SelfF s [] Γ p β) :
    ∃ r, s.sig.Self [] (envOf Γ) own (.rcd r) ∧ (p.subst own).IsMod r (s.funs own (.bind (typesOf s own) Γ) β s.sig.kinds.length) ∧ (Ty.rcd r).WF [] .ty := by
  obtain ⟨r, ⟨r₀, h₁, h₁'⟩, h₂, h₃⟩ := h
  have hw := h₂.wf.mp h₃
  cases h₁'
  obtain ⟨e₁, ls, hw₀⟩ := typeFields_subst ho s.sig.types 0 hw.1
  have eo : (fun j => (Ty.con (([] : List Kind).length + j)).subst own) = own := funext fun j => by simp [Ty.subst]
  have hs₀ : Repl [] [] own := fun i k h => by simp at h
  have h₄ := Row_subst hs₀ hΓ (s' := own) ho (fun i h => absurd h (Nat.not_lt_zero _)) (fun j => .inl ⟨_, rfl⟩) s.sig.fields hw₀ h₁
  rw [eo, closed_subst hΓ] at h₄
  rw [eo] at e₁
  refine ⟨_, ⟨r₀.subst own, ?_, rfl⟩, ?_, ?_⟩
  · cases hr : s.sig.rest with
    | none => rw [hr] at h₄; exact h₄
    | some _ => rw [hr] at h₄; simpa [Ty.subst] using h₄
  · have := Den.isMod_subst own h₂
    rw [funs_subst (own := fun j => .con (([] : List Kind).length + j)) ho s _ fun j m hm => own_wf s [] (s.sig.kinds.length + j) _ (kinds_con hm), Den.subst, typesOf_subst hs ho (own_wf s []), eo, closed_subst hΓ, closed_subst hβ, e₁] at this; exact this
  · have := Ty.subst_WF (k := .row []) ho (hw.1.mono_row (by simp))
    rw [e₁] at this; exact this

theorem funs_has {Γ m₀ big : Den} {v : V} (hΓ : Γ.WF []) (hm₀ : m₀.WF []) (h₀ : Has Ψ [v] m₀) (hb : big.WF []) (h : Has Ψ [v] big) {own : Nat → Ty} {β : Den} : ∀ {s : SigF} {n : Nat}, (s.isLarge → Big β ∧ Has Ψ [v] β) → MatFuns Typing [] Γ m₀ big own s n → Big (s.funs own Γ β n) ∧ Has Ψ [v] (s.funs own Γ β n)
  | .base _, _, _, _ => ⟨trivial, .nil _⟩
  | .large _ _ _, _, hβ, _ => hβ rfl
  | .val l j w s, n, hβ, ⟨⟨t, h₁, h₂⟩, h₃⟩ => by
    have ih := funs_has hΓ hm₀ h₀ hb h (s := s) hβ h₃
    have hd : (Den.bind m₀ .nil).WF ([] ++ List.replicate j .ty) := ⟨hm₀.weaken _, trivial⟩
    have ht := typing_WF h₁ hd
    rw [List.append_nil] at ht
    -- the value has the type for each choice
    have key : ∀ us : Nat → Ty, (∀ i, i < j → (us i).WF [] .ty) → ∃ x, v.look l = some x ∧ Has Ψ [x] (.sm (t.subst us)) := fun us hus => by
      have hr : Repl ([] ++ List.replicate j .ty) [] us := fun i k hi => by
        simp only [List.nil_append] at hi
        obtain ⟨h₄, h₅⟩ := List.getElem?_eq_some_iff.mp hi
        simp at h₄ h₅; subst h₅; exact hus i h₄
      have h₄ := typing_subst h₁ hr hd
      rw [Den.subst_congr up_old (d := .sm t) ht, show (Den.bind m₀ .nil).subst us = .bind (m₀.subst us) .nil from rfl, closed_subst hm₀] at h₄
      obtain ⟨x, h₅, h₆⟩ := value_has _ _ (vs := [v]) rfl (show (Den.bind m₀ .nil).WF [] from ⟨hm₀, trivial⟩) (.bind h₀ (.nil _)) h₄
      exact ⟨x, h₅, h₆⟩
    obtain ⟨x, hx, _⟩ := key (fun _ => .int) fun _ _ => trivial
    refine ⟨ih.1, .field hx (.all fun us hus hnil t' ht' hw' => ?_) ih.2⟩
    obtain ⟨x', hx', h₄⟩ := key us hus
    obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
    have hr : Repl ([] ++ List.replicate j .ty) [] us := fun i k hi => by
      simp only [List.nil_append] at hi
      obtain ⟨h₄, h₅⟩ := List.getElem?_eq_some_iff.mp hi
      simp at h₄ h₅; subst h₅; exact hus i h₄
    have h₅ := Is_subst hr (hΓ.weaken _) hr (fun _ _ => rfl) (fun i => by unfold news; split; exact .inl ⟨_, rfl⟩; exact .inr ⟨.row [], trivial⟩) w (k := .ty) ht h₂
    rw [closed_subst hΓ, show (fun i => (news ([] : List Kind).length j i).subst us) = us from funext fun i => by
      unfold news; split
      · simp [Ty.subst]
      · next hi => exact (hnil i (Nat.le_of_not_lt hi)).symm] at h₅
    rw [Is_one w ht' h₅]; exact h₄
  | .con l _ s, n, hβ, ⟨⟨b, h₁, _⟩, h₂⟩ => by
    obtain ⟨w, h₃, _⟩ := big_look h h₁
    have := funs_has hΓ hm₀ h₀ hb h (s := s) hβ h₂
    exact ⟨this.1, .field h₃ (.tc _ _ _) this.2⟩
  | .func l a b s, n, hβ, ⟨⟨F, p, ms, d, own', h₁, ha, hr, hp, hc, hok, hm⟩, h₂⟩ => by
    obtain ⟨w, h₃, h₄⟩ := big_look h h₁
    have := funs_has hΓ hm₀ h₀ hb h (s := s) hβ h₂
    exact ⟨this.1, .field h₃ (.view h₄ (Den.look_WF hb h₁) hr hp hc hok hm) this.2⟩

/-- **A module that matches a signature is one of it.** -/
theorem mat_has {s : SigF} {Γ a p : Den} {own : Nat → Ty} {v : V} (hs : s.WF) (hΓ : Γ.WF []) (ha : a.WF []) (hm : Typing.mat s [] Γ a own) {β : Den} (hw : β.WF []) (hβ : s.isLarge → Big β ∧ Has Ψ [v] β) (hp : SelfF s [] Γ p β)
    (h : Has Ψ [v] a) : Has Ψ [v] (p.subst own) := by
  obtain ⟨r, h₁, h₂, h₃⟩ := self_at hs hΓ (mat_fits hm ha) hw hp
  obtain ⟨r₀, big, r₁, h₄, hlow, h₅, h₆, _⟩ := typing_elim.2 _ _ _ _ _ hm
  have hv := (mod_iff h₄).mp h
  have hwa := h₄.wf.mp ha
  have hv₁ : Has Ψ [v] (.sm (.rcd r₁)) := (mod_iff (.inl ⟨rfl, rfl⟩)).mpr ⟨hv.1, low_has ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩ (fun {d t w} h hd hw => inst_has h hd hw) hv.2.1 hwa.2 (ls := []) (by simp) (by rw [List.append_nil]; exact hwa.1) hlow hv.2.2.2, trivial, .nil _⟩
  have h₇ := hv₁.sub (Match_sub hΓ h₅ h₃ h₁)
  have h₈ := (mod_iff (.inl ⟨rfl, rfl⟩)).mp h₇
  have h₉ := funs_has (Γ := .bind (typesOf s own) Γ) ⟨typesOf_WF hs (mat_fits hm ha), hΓ⟩ ha h hwa.2 hv.2.2.2 hβ h₆
  exact (mod_iff h₂).mpr ⟨h₈.1, h₈.2.1, h₉.1, h₉.2⟩

/-! ## Safety -/

/-- The store has a value of the right type in each cell. -/
def Ok (Ψ : List Ty) (σ : List V) : Prop := σ.length = Ψ.length ∧ ∀ (i : Nat) (a : Ty), Ψ[i]? = some a → ∃ v, σ[i]? = some v ∧ Has Ψ [v] (.sm a)

theorem Ok.set {σ : List V} (h : Ok Ψ σ) {i : Nat} {a : Ty} {v : V} (hi : Ψ[i]? = some a) (hv : Has Ψ [v] (.sm a)) : Ok Ψ (σ.set i v) := by
  refine ⟨by rw [List.length_set]; exact h.1, fun j b hj => ?_⟩
  by_cases e : i = j
  · subst e; rw [hi] at hj; cases hj
    exact ⟨v, by rw [List.getElem?_set_self (by rw [h.1]; exact (List.getElem?_eq_some_iff.mp hi).1)], hv⟩
  · rw [List.getElem?_set_ne e]; exact h.2 j b hj

theorem Ok.push {σ : List V} (h : Ok Ψ σ) {a : Ty} {v : V} (hv : Has Ψ [v] (.sm a)) : Ok (Ψ ++ [a]) (σ ++ [v]) := by
  refine ⟨by simp [h.1], fun j b hj => ?_⟩
  have hp : Ψ <+: Ψ ++ [a] := List.prefix_append _ _
  by_cases e : j < Ψ.length
  · rw [List.getElem?_append_left e] at hj
    obtain ⟨w, h₁, h₂⟩ := h.2 j b hj
    exact ⟨w, by rw [List.getElem?_append_left (by rw [h.1]; exact e)]; exact h₁, h₂.more hp⟩
  · have hlt := (List.getElem?_eq_some_iff.mp hj).1
    obtain rfl : j = Ψ.length := by simp at hlt; omega
    simp only [List.getElem?_concat_length, Option.some.injEq] at hj; subst hj
    exact ⟨v, by rw [← h.1]; simp, hv.more hp⟩

/-- The run does not go wrong, and a value has the type, for some types in the place of the new abstract ones. -/
def Fine (Ψ : List Ty) (ns : List Kind) (d : Den) : R → Prop
  | .val v σ => ∃ Ψ', Ψ <+: Ψ' ∧ Ok Ψ' σ ∧ ∃ τ, Repl ns [] τ ∧ Has Ψ' [v] (d.subst τ)
  | .wrong => False
  | .more => True

theorem Fine.then {ns ns' : List Kind} {d d' : Den} {r : R} {k : V → List V → R} (h : Fine Ψ ns d r)
    (hk : ∀ Ψ' v σ τ, Ψ <+: Ψ' → Ok Ψ' σ → Repl ns [] τ → Has Ψ' [v] (d.subst τ) → Fine Ψ' ns' d' (k v σ)) : Fine Ψ ns' d' (r.then k) := by
  cases r with
  | wrong => exact h
  | more => trivial
  | val v σ =>
    obtain ⟨Ψ', hp, ho, τ, hτ, hv⟩ := h
    have := hk Ψ' v σ τ hp ho hτ hv
    simp only [R.then]
    cases hr : k v σ with
    | wrong => rw [hr] at this; exact this
    | more => trivial
    | val w σ' =>
      rw [hr] at this
      obtain ⟨Ψ₂, hp₂, h⟩ := this
      exact ⟨Ψ₂, hp.trans hp₂, h⟩

theorem repl_nil {K : List Kind} (s : Nat → Ty) : Repl [] K s := fun i k h => by simp at h

theorem Fine.closed {d : Den} {v : V} {σ : List V} (ho : Ok Ψ σ) (hd : d.WF []) (h : Has Ψ [v] d) : Fine Ψ [] d (.val v σ) :=
  ⟨Ψ, List.prefix_refl _, ho, .con, repl_nil _, by rw [closed_subst hd]; exact h⟩

theorem Repl.comp {K K₂ K₃ : List Kind} {s s' : Nat → Ty} (h : Repl K K₂ s) (h' : Repl K₂ K₃ s') : Repl K K₃ fun i => (s i).subst s' := fun i k hi => Ty.subst_WF h' (h i k hi)

/-- Applying a value -/
def applyV (n : Nat) (u v : V) (σ : List V) : R :=
  match u with
  | .clo env' b => run n (v :: env') σ b
  | .rd i => match σ[i]? with | some w => .val w σ | none => .wrong
  | .wr i => if i < σ.length then .val .rnil (σ.set i v) else .wrong
  | _ => .wrong

theorem subst_typing : Typing.Le Subst := typing_le subst_step

theorem call_parts {s : SigF} {Γ a : Den} {v : V} {own : Nat → Ty} (hs : s.WF) (ha : a.WF []) (hv : Has Ψ [v] a) (hm : Typing.mat (s.at a.bigOf) [] Γ a own) :
    (s.at a.bigOf).WF ∧ (s.others a.bigOf).WF [] ∧ ((s.at a.bigOf).isLarge → Big (s.others a.bigOf) ∧ Has Ψ [v] (s.others a.bigOf)) := by
  obtain ⟨r, h⟩ := mat_isMod hm
  have := (mod_iff h).mp hv
  exact ⟨SigF.wide_WF hs, SigF.others_WF (bigOf_WF ha), fun _ => big_others s this.2.2.1 this.2.2.2⟩

/-- Calling a functor, if runs of `n` steps are fine -/
theorem call_fine {n : Nat} (ih : ∀ {e : ExpF} {Γ : Den} {ns : List Kind} {d : Den} {vs σ : List V}, Typing.has e [] Γ ns d → Γ.WF [] → Has Ψ vs Γ → Ok Ψ σ → Fine Ψ ns d (run n vs σ e))
    {l : List V} {F : Den} (h : Has Ψ l F) : ∀ {u : V}, l = [u] → F.WF [] → ∀ {a d : Den} {ns : List Kind} {v : V} {σ : List V}, Call Typing F [] a ns d → a.WF [] → Has Ψ [v] a → Ok Ψ σ →
      Fine Ψ ns d (applyV n u v σ) := by
  induction h with
  | @fct vs s e Γ henv _ =>
    intro u e' hF a d ns v σ hc ha hv ho
    cases e'
    obtain ⟨_, _, _, e', _, own, p, b, hm, hp, hb, rfl⟩ := hc
    cases e'
    obtain ⟨hs₁, hw₁, hβ₁⟩ := call_parts hF.1 ha hv hm
    generalize s.at a.bigOf = s₁ at hm hp hb hs₁ hβ₁ ⊢
    have hown := mat_fits hm ha
    have hpw : p.WF s₁.kinds := hp.choose_spec.2.2
    have h₁ := typing_subst hb hown ⟨hpw, hF.2.weaken s₁.kinds⟩
    rw [Den.subst, closed_subst hF.2] at h₁
    have h₂ := ih h₁ ⟨Den.subst_WF hown hpw, hF.2⟩ (.bind (mat_has hs₁ hF.2 ha hm hw₁ hβ₁ hp hv) henv) ho
    have e : up (([] : List Kind) ++ s₁.kinds).length ([] : List Kind).length own = fill ([] : List Kind).length s₁.kinds.length own := funext fun i => by simp [up, fill]
    rw [e] at h₂; exact h₂
  | @view u₀ s r Γ F p₀ d₁ ms own₀ hv₀ hF₀ hr hp₁ hc₁ hok₁ hm₁ ih₀ =>
    intro u e' hF a d ns v σ hc ha hv ho
    cases e'
    obtain ⟨_, _, _, e', hok, own, p', b, hm, hp, hb, rfl⟩ := hc
    cases e'
    -- the large fields of the rest are known now
    obtain ⟨p, d₀, hp₀, hc₀, hm₀⟩ := view_at (K := []) hF.1 hr hF.2 hF₀ (bigOf_WF ha) hok hp₁ hc₁ hok₁ hm₁
    simp only [List.nil_append] at hc₀ hm₀
    obtain rfl := Self_one hp₀ hp
    obtain ⟨hs₁, hw₁, hβ₁⟩ := call_parts hF.1 ha hv hm
    generalize s.at a.bigOf = s₁ at hm hp hb hs₁ hβ₁ hp₀ hc₀ hm₀ ⊢
    have hown := mat_fits hm ha
    have hpw : p.WF s₁.kinds := hp.choose_spec.2.2
    have hw := mat_has hs₁ hF.2 ha hm hw₁ hβ₁ hp hv
    -- call the functor behind the view
    have hc₁ := call_subst (Call_mono subst_typing hc₀) (hF₀.weaken s₁.kinds) hpw hown
    rw [closed_subst hF₀] at hc₁
    have h₁ := ih₀ rfl hF₀ hc₁ (Den.subst_WF hown hpw) hw ho
    have hd₀ : d₀.WF (s₁.kinds ++ ms) := call_WF hc₀ (hF₀.weaken s₁.kinds) hpw
    obtain ⟨rfl, hr', hb⟩ := typing_iff.mp hb
    cases hrun : applyV n u₀ v σ with
    | wrong => rw [hrun] at h₁; exact h₁
    | more => trivial
    | val x σ' =>
      rw [hrun] at h₁
      obtain ⟨Ψ', hpre, ho', τ, hτ, hx⟩ := h₁
      refine ⟨Ψ', hpre, ho', ?_⟩
      have hup : Repl (s₁.kinds ++ ms) ([] ++ ms) (up s₁.kinds.length ([] : List Kind).length own) := hown.up ms
      have hs' := Repl.comp hup hτ
      rw [Den.subst_subst hup hτ hd₀] at hx
      have h₂ := (subst_typing.2 _ _ _ _ _ hm₀).2 [] _ hs' (show (Den.bind p Γ).WF _ from ⟨hpw.weaken ms, (hF.2.weaken s₁.kinds).weaken ms⟩) hr hd₀
      -- the parameter does not mention what the call makes
      have ep : p.subst (fun i => (up s₁.kinds.length ([] : List Kind).length own i).subst τ) = p.subst own := by
        refine Den.subst_congr (K := s₁.kinds) (fun i hi => ?_) hpw
        rw [up_old i hi]; exact Ty.subst_id (fun _ h => absurd h (Nat.not_lt_zero _)) (hown i _ (List.getElem?_eq_getElem hi))
      rw [Den.subst, closed_subst hF.2, ep] at h₂
      have hb' := SelfF_subst (K := s₁.kinds) (Γ := .bind p Γ) hown ⟨hpw, hF.2.weaken s₁.kinds⟩ hr (β := .tail false) trivial hb
      rw [show (Den.bind p Γ).subst own = .bind (p.subst own) (Γ.subst own) from rfl, closed_subst hF.2] at hb'
      have hd := Den.subst_WF hs' hd₀
      have h₃ := mat_has (Γ := .bind (p.subst own) Γ) hr ⟨Den.subst_WF hown hpw, hF.2⟩ hd h₂ (β := .tail false) trivial (fun _ => ⟨trivial, .tail _ _⟩) hb' hx
      have e : up (([] : List Kind) ++ s₁.kinds).length ([] : List Kind).length own = fill ([] : List Kind).length s₁.kinds.length own := funext fun i => by simp [up, fill]
      refine ⟨_, mat_fits h₂ hd, ?_⟩
      rw [← e]; exact h₃
  | bind _ _ _ _ => exact fun _ _ _ _ _ _ _ ⟨_, _, _, e, _⟩ => by cases e
  | _ => exact fun _ _ _ _ _ _ _ ⟨_, _, _, e, _⟩ => by cases e

/-- **Runs of typable programs are fine.** -/
theorem run_fine : ∀ (n : Nat) {Ψ : List Ty} {e : ExpF} {Γ : Den} {ns : List Kind} {d : Den} {vs σ : List V}, Typing.has e [] Γ ns d → Γ.WF [] → Has Ψ vs Γ → Ok Ψ σ → Fine Ψ ns d (run n vs σ e)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | n + 1, Ψ, e, Γ, ns, d, vs, σ, ht, hΓ, henv, ho => by
    have hdw := typing_WF ht hΓ
    have h := typing_iff.mp ht
    -- a part of the program that makes nothing abstract that is still visible
    have part : ∀ {Ψ' : List Ty} {e : ExpF} {ms ns' : List Kind} {a d' : Den} {σ : List V} {k : V → List V → R}, Ψ <+: Ψ' → Typing.has e [] Γ ms a → a.WF [] → Ok Ψ' σ →
        (∀ Ψ₂ v σ, Ψ' <+: Ψ₂ → Ok Ψ₂ σ → Has Ψ₂ [v] a → Fine Ψ₂ ns' d' (k v σ)) → Fine Ψ' ns' d' ((run n vs σ e).then k) := fun hp h ha ho hk =>
      (run_fine n h hΓ (henv.more hp) ho).then fun Ψ₂ v σ τ hp₂ ho₂ _ hv => hk Ψ₂ v σ hp₂ ho₂ (by rwa [closed_subst ha] at hv)
    have refl := List.prefix_refl Ψ
    have val : ∀ {e : ExpF}, e.isValue → Typing.has e [] Γ ns d → ns = [] → (∀ v, value vs e = some v → run (n + 1) vs σ e = .val v σ) → Fine Ψ ns d (run (n + 1) vs σ e) := fun hv h hn hr => by
      subst hn
      obtain ⟨v, h₁, h₂⟩ := value_has Γ _ hv hΓ henv h
      rw [hr v h₁]; exact .closed ho hdw h₂
    cases e with
    | var x => exact val rfl ht h.1 fun v hv => by simp only [value] at hv; simp only [run, hv]
    | int => exact val rfl ht h.1 fun v hv => by cases hv; rfl
    | bool => exact val rfl ht h.1 fun v hv => by cases hv; rfl
    | emp => exact val rfl ht h.1 fun v hv => by cases hv; rfl
    | typ w => exact val rfl ht h.1 fun v hv => by cases hv; rfl
    | tcon m w => exact val rfl ht h.1 fun v hv => by cases hv; rfl
    | lam e => exact val rfl ht h.1 fun v hv => by cases hv; rfl
    | fn s e => exact val rfl ht h.1 fun v hv => by cases hv; rfl
    | any s => trivial
    | anyV n w => trivial
    | low e =>
      obtain ⟨rfl, m, ms, t, h₁, hwm, rfl, hd⟩ := h
      have := part (k := fun v σ => .val v σ) (d' := .sm t) (ns' := []) refl h₁ hwm ho fun Ψ₂ u σ hp ho₂ hu => .closed ho₂ hdw ?_
      · show Fine Ψ [] _ (run n vs σ e)
        cases hr : run n vs σ e <;> rw [hr] at this <;> exact this
      · exact low_use (Ψ := Ψ₂) ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩ (fun {d t w} h hd hw => inst_has h hd hw) hwm hd hu
    | extP e l e' =>
      obtain ⟨rfl, hv, m, r, big, a, ms, h₁, hm, hwm, hr, hl, h₂, hd⟩ := h
      refine part refl h₁ hwm ho fun Ψ₂ u σ hp ho₂ hu => ?_
      obtain ⟨v, h₃, _⟩ := value_has (Ψ := Ψ₂) Γ e' hv hΓ (henv.more hp) h₂
      have h₄ := (mod_iff hm).mp hu
      rcases run_value (σ := σ) n hv h₃ with hr' | hr'
      · rw [hr']; trivial
      · rw [hr']; simp only [R.then, h₄.1, ite_true]
        exact .closed ho₂ hdw (h₄.ext (look_of_WF hr List.mem_cons_self) hl (.poly (henv.more hp) hv h₃) (.inr ⟨id, hd⟩))
    | app f e =>
      have split : ∀ {F a : Den} {ms ms' : List Kind}, Typing.has f [] Γ ms F → F.WF [] → Typing.has e [] Γ ms' a → a.WF [] →
          (∀ Ψ' u v σ, Ok Ψ' σ → Has Ψ' [u] F → Has Ψ' [v] a → Fine Ψ' ns d (applyV n u v σ)) → Fine Ψ ns d (run (n + 1) vs σ (.app f e)) := fun h₁ hF h₂ ha hk =>
        part refl h₁ hF ho fun Ψ₂ u σ hp ho₂ hu => part hp h₂ ha ho₂ fun Ψ₃ v σ hp₃ ho₃ hv => hk Ψ₃ u v σ ho₃ (hu.more hp₃) hv
      rcases h with ⟨rfl, a, b, ms, ms', rfl, h₁, hw, h₂⟩ | ⟨F, a, ms, ms', h₁, hF, h₂, ha, hc⟩
      · refine split h₁ hw h₂ hw.1 fun Ψ' u v σ ho hu hv => ?_
        cases hu with
        | lam henv' hΓ' hb hb₀ hs =>
          have := run_fine n hb ⟨hw.1, hΓ'⟩ (.bind hv henv') ho
          show Fine Ψ' [] _ (run n _ σ _)
          cases hr : run n (v :: _) σ _ with
          | wrong => rw [hr] at this; exact this
          | more => trivial
          | val x σ' =>
            rw [hr] at this
            obtain ⟨Ψ₂, hp, ho₂, τ, _, hx⟩ := this
            rw [closed_subst (d := .sm _) hb₀] at hx
            exact ⟨Ψ₂, hp, ho₂, τ, repl_nil _, by rw [closed_subst (d := .sm b) hw.2]; exact hx.sub hs⟩
        | rd hi hs =>
          obtain ⟨w, h₃, h₄⟩ := ho.2 _ _ hi
          simp only [applyV, h₃]; exact .closed ho hw.2 (h₄.sub hs)
        | wr hi hs =>
          have := (List.getElem?_eq_some_iff.mp hi).1
          simp only [applyV, show _ < σ.length from by rw [ho.1]; exact this, ite_true]
          exact .closed (ho.set hi hv) hw.2 (Has.sub hs ((mod_iff (.inl ⟨rfl, rfl⟩)).mpr ⟨rfl, (fun _ _ h => by cases h), trivial, .nil _⟩))
      · exact split h₁ hF h₂ ha fun Ψ' u v σ ho hu hv => call_fine (fun h hΓ henv ho => run_fine n h hΓ henv ho) hu rfl hF hc ha hv ho
    | ext e l e' =>
      obtain ⟨rfl, m, r, big, a, ms, ms', h₁, hm, hwm, hr, hl, h₂, ha, hd⟩ := h
      refine part refl h₁ hwm ho fun Ψ₂ u σ hp ho₂ hu => part hp h₂ ha ho₂ fun Ψ₃ v σ hp₃ ho₃ hv => ?_
      have h₃ := (mod_iff hm).mp (hu.more hp₃)
      simp only [h₃.1, ite_true]
      exact .closed ho₃ hdw (h₃.ext (look_of_WF hr List.mem_cons_self) hl hv hd)
    | drop e l =>
      obtain ⟨rfl, m, r, big, ms, h₁, hm, hwm, hd⟩ := h
      refine part refl h₁ hwm ho fun Ψ₂ u σ hp ho₂ hu => ?_
      have h₃ := (mod_iff hm).mp hu
      simp only [h₃.1, ite_true]
      exact .closed ho₂ hdw (h₃.drop (hm.wf.mp hwm).1 (hm.wf.mp hwm).2 hd)
    | dot e l =>
      obtain ⟨rfl, m, r, big, ms, h₁, hm, hwm, hd⟩ := h
      refine part refl h₁ hwm ho fun Ψ₂ u σ hp ho₂ hu => ?_
      obtain ⟨w, h₃, h₄⟩ := ((mod_iff hm).mp hu).dot (P := fun e Γ₀ => Typing.has e [] Γ₀ [] d) hd fun e Γ₀ a w hl hw ht => use_has hw ht fun hv vs h => value_has Γ₀ e hv (Den.look_WF (hm.wf.mp hwm).2 hl).1 h ht
      simp only [h₃]; exact .closed ho₂ hdw h₄
    | «seal» e s =>
      obtain ⟨rfl, hs, a, own, ms, h₁, ha, _, hm, hp⟩ := h
      have := run_fine n h₁ hΓ henv ho
      show Fine Ψ _ _ (run n vs σ e)
      cases hr : run n vs σ e with
      | wrong => rw [hr] at this; exact this
      | more => trivial
      | val x σ' =>
        rw [hr] at this
        obtain ⟨Ψ₂, hpre, ho₂, τ, _, hx⟩ := this
        rw [closed_subst ha] at hx
        exact ⟨Ψ₂, hpre, ho₂, own, mat_fits hm ha, mat_has hs hΓ ha hm (β := .tail false) trivial (fun _ => ⟨trivial, .tail _ _⟩) hp hx⟩
    | ref e =>
      obtain ⟨rfl, a, ms, rfl, h₁, ha⟩ := h
      refine part refl h₁ ha ho fun Ψ₂ v σ hp ho₂ hv => ?_
      refine ⟨Ψ₂ ++ [a], List.prefix_append _ _, ho₂.push hv, .con, repl_nil _, ?_⟩
      rw [closed_subst hdw]
      have hi : (Ψ₂ ++ [a])[σ.length]? = some a := by rw [ho₂.1]; simp
      refine (mod_iff (.inl ⟨rfl, rfl⟩)).mpr ⟨rfl, fun l t h => ?_, trivial, .nil _⟩
      by_cases e₁ : l = "get"
      · subst e₁; simp only [Ty.look, ite_true, Option.some.injEq] at h; subst h; exact ⟨_, by simp [V.look], .rd hi (.refl _)⟩
      · by_cases e₂ : l = "set"
        · subst e₂; simp only [Ty.look, e₁, ite_true, ite_false, Option.some.injEq] at h; subst h; exact ⟨_, by simp [V.look], .wr hi (.refl _)⟩
        · simp [Ty.look, e₁, e₂] at h
    | let_ e e' =>
      simp only [Step] at h
      split at h
      · next hv =>
        obtain ⟨a, h₁, h₂⟩ := h
        obtain ⟨v, h₃, _⟩ := value_has Γ e hv hΓ henv h₁
        have ha : a.WF [] := typing_WF h₁ hΓ
        simp only [run]
        rcases run_value (σ := σ) n hv h₃ with hr | hr
        · rw [hr]; trivial
        · rw [hr]; exact run_fine n h₂ ⟨⟨hΓ, ha⟩, hΓ⟩ (.bind (.poly henv hv h₃) henv) ho
      · obtain ⟨ms, a, ns', rfl, h₁, h₂⟩ := h
        have ha : a.WF ms := typing_WF h₁ hΓ
        refine (run_fine n h₁ hΓ henv ho).then fun Ψ₂ v σ τ hp ho₂ hτ hv => ?_
        have h₃ := typing_subst h₂ hτ ⟨ha, hΓ.weaken ms⟩
        rw [Den.subst, closed_subst hΓ] at h₃
        have := run_fine n h₃ ⟨Den.subst_WF hτ ha, hΓ⟩ (.bind hv (henv.more hp)) ho₂
        cases hr : run n (v :: vs) σ e' with
        | wrong => rw [hr] at this; exact this
        | more => trivial
        | val x σ' =>
          rw [hr] at this
          obtain ⟨Ψ₃, hp₃, ho₃, τ', hτ', hx⟩ := this
          have hup : Repl (ms ++ ns') ([] ++ ns') (up ms.length ([] : List Kind).length τ) := hτ.up ns'
          refine ⟨Ψ₃, hp₃, ho₃, _, Repl.comp hup hτ', ?_⟩
          rw [← Den.subst_subst hup hτ' hdw]; exact hx

/-- **Safety, with references.** A program that has a type does not go wrong. -/
theorem run_safe {e : ExpF} {ns : List Kind} {d : Den} (h : HasDen e [] .nil ns d) (n : Nat) : run n [] [] e ≠ .wrong := fun hn => by
  have := run_fine n (Ψ := []) (σ := []) h trivial (.nil []) ⟨rfl, fun _ _ h => by simp at h⟩
  rw [hn] at this; exact this

/-- A program of type `int` that ends gives an integer. -/
theorem run_int {e : ExpF} {ns : List Kind} (h : HasDen e [] .nil ns (.sm .int)) {n : Nat} {v : V} {σ : List V} (hn : run n [] [] e = .val v σ) : v = .int := by
  have := run_fine n (Ψ := []) (σ := []) h trivial (.nil []) ⟨rfl, fun _ _ h => by simp at h⟩
  rw [hn] at this
  obtain ⟨_, _, _, _, _, h⟩ := this
  cases h; rfl

end

end OneML.Principal.Store
