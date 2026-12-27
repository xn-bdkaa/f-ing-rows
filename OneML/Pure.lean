import OneML.ExamplesPrincipal

/-!
# Pure functors (`docs/inference-parity.md`)

A pure functor gives the same abstract types when it is called twice with the same argument types. In 1ML the abstract types of its result are functions of the types of the
argument. Here nothing new is needed for this: such a function is a type constructor, and signatures can hide constructors. The signature

  `f : (X : {type t; …}) => {type u; w : u}`

is written as

  `type f.u a;  f : (X : {type t; …}) -> {u : [= f.u X.t]; w : f.u X.t}`

(`pureSig`), and the module that is sealed says what `f.u` is (`pureSeal`). So all theorems hold for pure functors: best types, safety, inference that stops.

`pure_call`: what a call gives has the type `f.u τ`, where `τ` is the type in the argument. It depends on nothing else.
-/

namespace OneML.Principal

open Ty

/-- Written types for the abstract types of a signature -/
def WTy.fill (f : Nat → WTy) : WTy → WTy
  | .own i => f i
  | .ownA i a => .ownA i (a.fill f)
  | .pathA x ls a => .pathA x ls (a.fill f)
  | .arr a b => .arr (a.fill f) (b.fill f)
  | .typ a => .typ (a.fill f)
  | .rcd r => .rcd (r.fill f)
  | .cons l a r => .cons l (a.fill f) (r.fill f)
  | w => w

/-- The constructor for the abstract type `u` of the result of `f` -/
def pureName (f u : String) : String := f ++ "." ++ u

/-- `f.u X.t`, in the result of `f`: name 0 is `X`, and name 1 has the abstract types of the signature around `f`. -/
def pureTy (f t u : String) : WTy := .pathA 1 [pureName f u] (.path 0 [t])

/-- `{u₁ : [= f.u₁ X.t]; …; fields}` -/
def pureFields (f t : String) : List String → WTy → WTy
  | [], w => w
  | u :: us, w => .cons u (.typ (pureTy f t u)) (pureFields f t us w)

/-- The result signature `{type u₁; …; fields}` of a pure functor whose argument has the type `t`. In `fields`, `own i` is `uᵢ`, name 0 is `X`; name 1 must not be used. -/
def pureRes (f t : String) (us : List String) (fields : WTy) : SigF :=
  .base ⟨[], pureFields f t us (fields.fill fun i => pureTy f t (us.getD i "")), none⟩

/-- `f : (X : arg) => {type u₁; …; fields}`, in front of the signature `s` -/
def pureSig (f t : String) (arg : SigF) (us : List String) (fields : WTy) (s : SigF) : SigF :=
  us.foldr (fun u s => .con (pureName f u) s) (.func f arg (pureRes f t us fields) s)

/-- `{f = e} :> {f : (X : arg) => {type u₁; …; fields}}`. The types `uᵢ` are given as functions of `X.t`: `reps`, where `bv` is `X.t`. -/
def pureSeal (e : ExpF) (f t : String) (arg : SigF) (us : List String) (reps : List WTy) (fields : WTy) : ExpF :=
  .seal (.ext ((us.zip reps).foldr (fun p m => .ext m (pureName f p.1) (.tcon p.2)) .emp) f e) (pureSig f t arg us fields (.base ⟨[], .nil, none⟩))

/-! ## What a call gives -/

section
variable {K : List Kind}

theorem pureFields_look {E : Env} {M : List Kind} {f t u : String} {w : WTy} : ∀ {us : List String} {r : Ty} {ls : List String}, u ∈ us → r.WF M (.row ls) → (pureFields f t us w).Row K E (fun i => .con (K.length + i)) .nil r M →
    ∃ a, r.look u = some (.typ a) ∧ (pureTy f t u).Is K E (fun i => .con (K.length + i)) a M
  | v :: us, _, ls, hu, hw, ⟨t₁, t₂, e, ⟨a, e', h₁⟩, h₂⟩ => by
    subst e; subst e'
    have hw := WF_of_insert hw
    by_cases h : u = v
    · subst h; exact ⟨a, look_insert (look_of_WF hw.2.2 List.mem_cons_self), h₁⟩
    · rw [look_insert_ne h]; exact pureFields_look ((List.mem_cons.mp hu).resolve_left h) hw.2.2 h₂

theorem typeFields_type {own : Nat → Ty} {M : List Kind} {l : String} {r : Ty} : ∀ {ts : List String} {i n : Nat} {ls : List String}, ts[i]? = some l → (Sig.typeFields own ts n r).WF M (.row ls) →
    (Sig.typeFields own ts n r).look l = some (.typ (own (n + i)))
  | v :: ts, 0, n, _, h, hw => by cases h; exact look_insert (look_of_WF (WF_of_insert hw).2.2 List.mem_cons_self)
  | v :: ts, i + 1, n, _, h, hw => by
    have hw := (WF_of_insert hw).2.2
    have ih := typeFields_type (ts := ts) (i := i) (n := n + 1) (by simpa using h) hw
    have hne : l ≠ v := fun e => by subst e; rw [look_of_WF hw List.mem_cons_self] at ih; cases ih
    rw [Sig.typeFields, look_insert_ne hne, ih, show n + 1 + i = n + (i + 1) by omega]

/-- **A pure functor.** `f` is a functor with the signature `(X : arg) => {type u₁; …}`, where `c` is the constructor for `u`. A call makes no new types, and its result has `u = c τ`, where `τ` is the type `t` of the
argument. So two calls whose arguments have the same type `t` give the same type `u`. -/
theorem pure_call {f t u : String} {arg : SigF} {us : List String} {fields : WTy} {D Γ a d : Den} {ns : List Kind} {c i : Nat} (hD : D.conV [pureName f u] = some (.app c .bv)) (hc : c < K.length)
    (ht : arg.sig.types[i]? = some t) (hu : u ∈ us) (hF : (Den.fct arg (.any (pureRes f t us fields)) (.bind D Γ)).WF K) (ha : a.WF K)
    (h : Call Typing (.fct arg (.any (pureRes f t us fields)) (.bind D Γ)) K a ns d) :
    ns = [] ∧ ∃ τ r r', a.IsMod r a.bigOf ∧ (r.look t = some (.typ τ) ∨ t ∈ a.bigOf.labels) ∧ d = .sm (.rcd r') ∧ r'.look u = some (.typ (.app c τ)) := by
  obtain ⟨_, _, _, e, _, own, p, b, hm, hp, hb, rfl⟩ := h
  cases e
  -- the type of the argument
  obtain ⟨r, big, r₀, h₁, h₂, ⟨_, e, h₃, _⟩, _⟩ := typing_elim.2 _ _ _ _ _ hm
  cases e
  have ht₁ : (arg.at a.bigOf).sig.types[i]? = some t := by unfold SigF.at; rw [(SigF.wide_labels _ arg).2.2.1]; exact ht
  have hlook := h₃ i t ht₁
  have hr : r.look t = some (.typ (own i)) ∨ t ∈ a.bigOf.labels := by
    refine Classical.byContradiction fun hn => ?_
    rw [not_or] at hn
    have eb := bigOf_mod h₁
    rw [eb] at hn
    -- without a large field `t`, instances do not change `t`
    have : ∀ {b : Den} {r' : Ty}, t ∉ b.labels → LowAt Typing K (arg.at a.bigOf).lows r b r' → r'.look t = r.look t := by
      intro b
      induction b with
      | nil => intro r' _ h; rw [show _ = _ from h]
      | tail k => intro r' _ h; cases k with
        | true => rw [show _ = _ from h]
        | false => rw [h.2]
      | field l d b _ ih =>
        intro r' hn h
        simp only [Den.labels, List.mem_cons, not_or] at hn
        unfold LowAt at h; split at h
        · obtain ⟨_, r₁, _, h₄, rfl⟩ := h; rw [look_insert_ne hn.1]; exact ih hn.2 h₄
        · exact ih hn.2 h
      | _ => intro r' _ h; exact h.elim
    exact hn.1 (by rw [← this hn.2 h₂]; exact hlook)
  -- the body: a module of the result signature
  obtain ⟨rfl, _, r₁, ⟨r₂, h₄, e₂⟩, h₅, h₆⟩ := typing_elim.1 _ _ _ _ _ hb
  cases e₂
  obtain rfl : b = .sm (.rcd r₂) := h₅.elim (·.1) fun h => absurd rfl h.2
  have hw₂ : r₂.WF (K ++ (arg.at a.bigOf).kinds) (.row []) := by have : (Den.sm (.rcd r₂)).WF ((K ++ (arg.at a.bigOf).kinds) ++ []) := h₆; rw [List.append_nil] at this; exact this
  obtain ⟨a₁, h₇, S, C, b₁, v, h₈, h₉, rfl, _, S', C', q, h₁₀, h₁₁, h₁₂⟩ := pureFields_look (K := K ++ (arg.at a.bigOf).kinds) hu (M := (K ++ (arg.at a.bigOf).kinds) ++ (pureRes f t us fields).kinds) (ls := []) h₆ h₄
  -- `f.u` is `c`, and `X.t` is the abstract type of the parameter
  have e₃ : D.conV [pureName f u] = some b₁ := envOf_con (Γ := .bind p (.bind D Γ)) (x := 1) h₈ h₉
  rw [hD] at e₃; cases e₃
  have e₄ : p.view = some q := envOf_get (Γ := .bind p (.bind D Γ)) (x := 0) h₁₀ h₁₁
  obtain ⟨r₃, ⟨r₄, _, e₅⟩, h₁₃, h₁₄⟩ := hp
  cases e₅
  have e₆ : q = .rcd (Sig.typeFields (fun i => .con (K.length + i)) (arg.at a.bigOf).sig.types 0 r₄) := by rcases h₁₃ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (cases e₄; rfl)
  subst e₆
  have hw₃ := (h₁₃.wf.mp h₁₄).1
  have h₁₅ := typeFields_type ht₁ hw₃
  simp only [follow, h₁₅, Option.bind_some, Option.some.injEq, Ty.typ.injEq] at h₁₂
  subst h₁₂
  -- the parameters are filled in
  have hfit := mat_fit hm ha
  have hi : i < (arg.at a.bigOf).kinds.length := by
    have := (List.getElem?_eq_some_iff.mp (kinds_small (kinds_types (List.getElem?_eq_some_iff.mp ht₁).1))).1; exact this
  refine ⟨rfl, own i, r, r₂.subst (fill K.length (arg.at a.bigOf).kinds.length own), by rw [bigOf_mod h₁]; exact h₁, hr, rfl, ?_⟩
  have := Ty.look_subst (K₂ := K) (s := fill K.length (arg.at a.bigOf).kinds.length own) (fun j k hj => by
    have := fill_WF (ns := []) hfit j k (by rw [List.append_nil]; exact hj)
    rwa [List.append_nil] at this) hw₂ h₇
  rw [this]
  simp only [Ty.subst, Ty.inst, fill, hc, ite_true, appTy, show ¬ K.length + (0 + i) < K.length by omega, show K.length + (0 + i) < K.length + (arg.at a.bigOf).kinds.length by omega, ite_false]
  congr 4; omega

/-- **Same argument type, same abstract type**: two calls of a pure functor with arguments that have the type field `t = τ` give results with the same type `u`. -/
theorem pure_same {f t u : String} {arg : SigF} {us : List String} {fields : WTy} {D Γ a a' d d' : Den} {ns ns' : List Kind} {c i : Nat} (hD : D.conV [pureName f u] = some (.app c .bv)) (hc : c < K.length)
    (ht : arg.sig.types[i]? = some t) (hu : u ∈ us) (hF : (Den.fct arg (.any (pureRes f t us fields)) (.bind D Γ)).WF K) (ha : a.WF K) (ha' : a'.WF K) {r r' τ : Ty}
    (hr : a.IsMod r a.bigOf) (hr' : a'.IsMod r' a'.bigOf) (hτ : r.look t = some (.typ τ)) (hτ' : r'.look t = some (.typ τ))
    (h : Call Typing (.fct arg (.any (pureRes f t us fields)) (.bind D Γ)) K a ns d) (h' : Call Typing (.fct arg (.any (pureRes f t us fields)) (.bind D Γ)) K a' ns' d') :
    ∃ q q', d = .sm (.rcd q) ∧ d' = .sm (.rcd q') ∧ q.look u = some (.typ (.app c τ)) ∧ q'.look u = q.look u := by
  have one : ∀ {a d : Den} {ns : List Kind} {r : Ty}, a.WF K → a.IsMod r a.bigOf → r.look t = some (.typ τ) → Call Typing (.fct arg (.any (pureRes f t us fields)) (.bind D Γ)) K a ns d →
      ∃ q, d = .sm (.rcd q) ∧ q.look u = some (.typ (.app c τ)) := fun {a d ns r} ha hr hτ h => by
    obtain ⟨_, τ', r₀, q, h₁, h₂, h₃, h₄⟩ := pure_call hD hc ht hu hF ha h
    have e : r₀ = r := by
      generalize a.bigOf = b at h₁ hr
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, hn⟩ <;> rcases hr with ⟨h, h'⟩ | ⟨h, _⟩ <;> cases h <;> rfl
    subst e
    have e : τ' = τ := by
      rcases h₂ with h₂ | h₂
      · rw [hτ] at h₂; cases h₂; rfl
      · rw [look_of_WF (hr.wf.mp ha).1 h₂] at hτ; cases hτ
    subst e
    exact ⟨q, h₃, h₄⟩
  obtain ⟨q, h₁, h₂⟩ := one ha hr hτ h
  obtain ⟨q', h₃, h₄⟩ := one ha' hr' hτ' h'
  exact ⟨q, q', h₁, h₃, h₂, h₄.trans h₂.symm⟩

end

/-! ## Programs -/

namespace Examples

/-- `X.t` -/
private def tX : WTy := .path 0 ["t"]
/-- `fun (X : {type t; v : t}) => {w = {x = X.v}; get = fun y => y.x}`, with `type u = {x : X.t}` -/
def mkBody : ExpF := .ext (.ext (.ext .emp "u" (.typ (.rcd (.cons "x" tX .nil)))) "w" (.ext .emp "x" (.dot (.var 0) "v"))) "get" (.lam (.dot (.var 0) "x"))
/-- `{f = …} :> {f : (X : {type t; v : t}) => {type u; w : u; get : u -> X.t}}` -/
def Mk : ExpF := pureSeal (.fn sigTF mkBody) "f" "t" sigTF ["u"] [.rcd (.cons "x" .bv .nil)] (.cons "w" (.own 0) (.cons "get" (.arr (.own 0) tX) .nil))
def mkSig : SigF := pureSig "f" "t" sigTF ["u"] (.cons "w" (.own 0) (.cons "get" (.arr (.own 0) tX) .nil)) (.base ⟨[], .nil, none⟩)
def mInt : ExpF := .ext (.ext .emp "t" (.typ .int)) "v" .int
def mBool : ExpF := .ext (.ext .emp "t" (.typ .bool)) "v" .bool
#guard run Mk = "new 1. {} + {f.u : type a => (t0 a); f : functor}"

/-- `let A = M.f a in let B = M.f b in A.get B.w`, where `M` is the last name -/
def two (a b : ExpF) : ExpF := .let_ (.app (.dot (.var 0) "f") a) (.let_ (.app (.dot (.var 1) "f") b) (.app (.dot (.var 1) "get") (.dot (.var 0) "w")))
-- Two calls with the same type share the abstract type; with different types they do not.
#guard run (.let_ Mk (two mInt mInt)) = "new 1. int"
#guard run (.let_ Mk (two mInt mBool)) = "no type"
#guard result (.let_ Mk (two mInt mInt)) = "int (0 cells)"
-- What the type is stays hidden.
#guard run (.let_ Mk (.dot (.dot (.app (.dot (.var 0) "f") mInt) "w") "x")) = "no type"
-- The same functor, sealed inside its body: each call makes a new type.
def mkGen : ExpF := .ext .emp "f" (.fn sigTF (.seal mkBody (.base ⟨["u"], .cons "w" (.own 0) (.cons "get" (.arr (.own 0) tX) .nil), none⟩)))
#guard run (.let_ mkGen (two mInt mInt)) = "no type"
-- `fun x => A.get x`: the hidden type is found.
#guard run (.let_ Mk (.let_ (.app (.dot (.var 0) "f") mInt) (.lam (.app (.dot (.var 1) "get") (.var 0))))) = "new 1. ((t0 int) -> int)"
-- `fun k => {p = k (M.f a).w; q = k (M.f b).w}`
def twice (a b : ExpF) : ExpF := .let_ Mk (.lam (.ext (.ext .emp "p" (.app (.var 0) (.dot (.app (.dot (.var 1) "f") a) "w"))) "q" (.app (.var 0) (.dot (.app (.dot (.var 1) "f") b) "w"))))
#guard run (twice mInt mInt) = "new 1. (((t0 int) -> '0) -> {p : '0; q : '0})"
#guard run (twice mInt mBool) = "no type"
-- A pure functor as a parameter: inside, two calls share the type, although nobody knows it.
#guard run (.app (.fn mkSig (two mInt mInt)) (.ext (.ext .emp "f.u" (.tcon (.rcd (.cons "x" .bv .nil)))) "f" (.fn sigTF mkBody))) = "int"
#guard run (.fn mkSig (two mInt mBool)) = "no type"
-- An open type next to a pure functor: `id id` may get the type `f.u X.t`.
#guard run (.let_ Mk (.let_ (.fn sigTF (.let_ (.app (.dot (.var 1) "f") (.var 0)) (.ext (.ext .emp "A" (.var 0)) "g" ididF))) (.let_ (.app (.var 0) mInt) (.app (.dot (.var 0) "g") (.dot (.dot (.var 0) "A") "w"))))) = "new 1. (t0 int)"
-- The type of the result must be the one that was given: `f.u a = {y : a}` does not fit.
#guard run (pureSeal (.fn sigTF mkBody) "f" "t" sigTF ["u"] [.rcd (.cons "y" .bv .nil)] (.cons "w" (.own 0) .nil)) = "no type"
-- A pure functor may make cells. Each call makes its own, of a shared abstract type: `{type u = references to X.t; w = ref X.v; get = fun r => !r}`.
def mkCell : ExpF := pureSeal (.fn sigTF (.ext (.ext (.ext .emp "u" (.typ (.rcd (.cons "get" (.arr (.rcd .nil) tX) (.cons "set" (.arr tX (.rcd .nil)) .nil))))) "w" (.ref (.dot (.var 0) "v"))) "get" (.lam (get (.var 0)))))
  "f" "t" sigTF ["u"] [.rcd (.cons "get" (.arr (.rcd .nil) .bv) (.cons "set" (.arr .bv (.rcd .nil)) .nil))] (.cons "w" (.own 0) (.cons "get" (.arr (.own 0) tX) .nil))
#guard run (.let_ mkCell (two mInt mInt)) = "new 1. int"
#guard result (.let_ mkCell (two mInt mInt)) = "int (2 cells)"

end Examples

end OneML.Principal
