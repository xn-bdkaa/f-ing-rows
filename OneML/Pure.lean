import OneML.ExamplesPrincipal

/-!
# Pure functors (`docs/inference-parity.md`)

A pure functor gives the same abstract types when it is called twice with the same argument types. In 1ML the abstract types of its result are functions of the types of the
argument. Here nothing new is needed for this: such a function is a type constructor, and signatures can hide constructors. The signature

  `f : (X : {type k; type v; …}) => {type u; w : u}`

is written as

  `type f.u a b;  f : (X : {type k; type v; …}) -> {u : [= f.u X.k X.v]; w : f.u X.k X.v}`

(`pureSig`), and the module that is sealed says what `f.u` is (`pureSeal`). So all theorems hold for pure functors: best types, safety, inference that stops.

`pure_call`: what a call gives has the type `f.u τ₀ … τₘ`, where the `τᵢ` are the types in the argument. It depends on nothing else.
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

/-- `a₀ → … → aₘ`: arguments of a constructor -/
def WTy.list : List WTy → WTy
  | [] => .int
  | [a] => a
  | a :: b :: as => .arr a (list (b :: as))

def Ty.list : List Ty → Ty
  | [] => .int
  | [a] => a
  | a :: b :: as => .arr a (list (b :: as))

/-- `f.u X.t₀ … X.tₘ`, in the result of `f`: name 0 is `X`, and name 1 has the abstract types of the signature around `f`. -/
def pureTy (f : String) (ts : List String) (u : String) : WTy := .pathA 1 [pureName f u] (WTy.list (ts.map fun t => .path 0 [t]))

/-- `{u₁ : [= f.u₁ X.t₀ …]; …; fields}` -/
def pureFields (f : String) (ts : List String) : List String → WTy → WTy
  | [], w => w
  | u :: us, w => .cons u (.typ (pureTy f ts u)) (pureFields f ts us w)

/-- The result signature `{type u₁; …; fields}` of a pure functor whose argument has the types `ts`. In `fields`, `own i` is `uᵢ`, name 0 is `X`; name 1 must not be used. -/
def pureRes (f : String) (ts us : List String) (fields : WTy) : SigF :=
  .base ⟨[], pureFields f ts us (fields.fill fun i => pureTy f ts (us.getD i "")), none⟩

/-- `f : (X : arg) => {type u₁; …; fields}`, in front of the signature `s` -/
def pureSig (f : String) (ts : List String) (arg : SigF) (us : List String) (fields : WTy) (s : SigF) : SigF :=
  us.foldr (fun u s => .con (pureName f u) (ts.length - 1) s) (.func f arg (pureRes f ts us fields) s)

/-- `{f = e} :> {f : (X : arg) => {type u₁; …; fields}}`. The types `uᵢ` are given as functions of the `X.tⱼ`: `reps`, where `bv m j` is `X.tⱼ`. -/
def pureSeal (e : ExpF) (f : String) (ts : List String) (arg : SigF) (us : List String) (reps : List WTy) (fields : WTy) : ExpF :=
  .seal (.ext ((us.zip reps).foldr (fun p m => .ext m (pureName f p.1) (.tcon (ts.length - 1) p.2)) .emp) f e) (pureSig f ts arg us fields (.base ⟨[], .nil, none⟩))

theorem WTy.list_shape : ∀ (as : List WTy), (WTy.list as).Shape (as.length - 1)
  | [] | [_] => trivial
  | _ :: b :: as => list_shape (b :: as)

theorem Ty.list_subst (s : Nat → Ty) : ∀ as : List Ty, (Ty.list as).subst s = Ty.list (as.map (Ty.subst s))
  | [] | [_] => rfl
  | a :: b :: as => by have := list_subst s (b :: as); simp only [Ty.list, List.map_cons, Ty.subst] at this ⊢; rw [this]

/-- What a list of arguments means -/
theorem list_is {K N : List Kind} {Γ : Env} {own : Nat → Ty} {p : Option Nat} {g : String → Ty} : ∀ {ts : List String} {t : Ty}, (∀ x ∈ ts, ∀ a, (WTy.path 0 [x]).Is K Γ own a N p → a = g x) →
    (WTy.list (ts.map fun x => .path 0 [x])).Is K Γ own t N p → t = Ty.list (ts.map g)
  | [], _, _, h => h
  | [x], _, hg, h => hg x (List.mem_singleton.mpr rfl) _ h
  | x :: y :: ts, _, hg, h => by
    obtain ⟨t₁, t₂, rfl, h₁, h₂⟩ := h
    rw [hg x List.mem_cons_self _ h₁, list_is (ts := y :: ts) (fun z hz => hg z (List.mem_cons_of_mem _ hz)) h₂]; rfl

/-! ## What a call gives -/

section
variable {K : List Kind}

theorem pureFields_look {E : Env} {M : List Kind} {f u : String} {ts : List String} {w : WTy} : ∀ {us : List String} {r : Ty} {ls : List String}, u ∈ us → r.WF M (.row ls) → (pureFields f ts us w).Row K E (fun i => .con (K.length + i)) .nil r M →
    ∃ a, r.look u = some (.typ a) ∧ (pureTy f ts u).Is K E (fun i => .con (K.length + i)) a M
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

/-- **A pure functor.** `f` is a functor with the signature `(X : arg) => {type u₁; …}`, where `c` is the constructor for `u`. A call makes no new types, and its result has `u = c (τ t₀) … (τ tₘ)`, where `τ t` is the type `t`
of the argument. So two calls whose arguments have the same types `ts` give the same type `u`. -/
theorem pure_call {f u : String} {ts : List String} {arg : SigF} {us : List String} {fields : WTy} {D Γ a d : Den} {ns : List Kind} {c : Nat} (hD : D.conV [pureName f u] = some (.lam (ts.length - 1) (.app c (.ids (ts.length - 1)))))
    (hc : c < K.length) (ht : ∀ t ∈ ts, t ∈ arg.sig.types) (hu : u ∈ us) (hF : (Den.fct arg (.any (pureRes f ts us fields)) (.bind D Γ)).WF K) (ha : a.WF K)
    (h : Call Typing (.fct arg (.any (pureRes f ts us fields)) (.bind D Γ)) K a ns d) :
    ns = [] ∧ ∃ (τ : String → Ty) (r r' : Ty), a.IsMod r a.bigOf ∧ (∀ t ∈ ts, r.look t = some (.typ (τ t)) ∨ t ∈ a.bigOf.labels) ∧ d = .sm (.rcd r') ∧ r'.look u = some (.typ (.app c (.list (ts.map τ)))) := by
  obtain ⟨_, _, _, e, _, own, p, b, hm, hp, hb, rfl⟩ := h
  cases e
  -- the types of the argument
  obtain ⟨r, big, r₀, h₁, h₂, ⟨_, e, h₃, _⟩, _⟩ := typing_elim.2 _ _ _ _ _ hm
  cases e
  have htypes : (arg.at a.bigOf).sig.types = arg.sig.types := by unfold SigF.at; exact (SigF.wide_labels _ arg).2.2.1
  let ix : String → Nat := fun t => arg.sig.types.idxOf t
  have hix : ∀ t ∈ ts, (arg.at a.bigOf).sig.types[ix t]? = some t := fun t h => by
    rw [htypes, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (ht t h)), List.getElem_idxOf]
  have hr : ∀ t ∈ ts, r.look t = some (.typ (own (ix t))) ∨ t ∈ a.bigOf.labels := fun t h => by
    have hlook := h₃ (ix t) t (hix t h)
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
  obtain ⟨a₁, h₇, S, C, m, b₁, v, h₈, h₉, rfl, hsh, _, hv⟩ := pureFields_look (K := K ++ (arg.at a.bigOf).kinds) hu (M := (K ++ (arg.at a.bigOf).kinds) ++ (pureRes f ts us fields).kinds) (ls := []) h₆ h₄
  -- `f.u` is `c`
  have e₃ : D.conV [pureName f u] = some (.lam m b₁) := envOf_con (Γ := .bind p (.bind D Γ)) (x := 1) h₈ h₉
  rw [hD] at e₃; cases e₃
  -- and each `X.t` is an abstract type of the parameter
  obtain ⟨r₃, ⟨r₄, _, e₅⟩, h₁₃, h₁₄⟩ := hp
  cases e₅
  have hsv := WTy.Is_shape hsh hv
  have hv := list_is (g := fun t => .con (K.length + ix t)) (fun t ht' x hx => by
    obtain ⟨S', C', q, h₁₀, h₁₁, h₁₂⟩ := hx
    have e₄ : p.view = some q := envOf_get (Γ := .bind p (.bind D Γ)) (x := 0) h₁₀ h₁₁
    have e₆ : q = .rcd (Sig.typeFields (fun i => .con (K.length + i)) (arg.at a.bigOf).sig.types 0 r₄) := by rcases h₁₃ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (cases e₄; rfl)
    subst e₆
    have h₁₅ := typeFields_type (hix t ht') (h₁₃.wf.mp h₁₄).1
    simp only [follow, h₁₅, Option.bind_some, Option.some.injEq, Ty.typ.injEq] at h₁₂
    rw [← h₁₂, Nat.zero_add]) hv
  subst hv
  -- the parameters are filled in
  have hfit := mat_fit hm ha
  refine ⟨rfl, fun t => own (ix t), r, r₂.subst (fill K.length (arg.at a.bigOf).kinds.length own), by rw [bigOf_mod h₁]; exact h₁, hr, rfl, ?_⟩
  have hl := Ty.look_subst (K₂ := K) (s := fill K.length (arg.at a.bigOf).kinds.length own) (fun j k hj => by
    have := fill_WF (ns := []) hfit j k (by rw [List.append_nil]; exact hj)
    rwa [List.append_nil] at this) hw₂ h₇
  rw [hl]
  show some (Ty.typ (appTy (fill K.length (arg.at a.bigOf).kinds.length own c) (((ids (ts.length - 1)).inst _).subst (fill K.length (arg.at a.bigOf).kinds.length own)))) = _
  rw [ids_inst hsv, Ty.list_subst, show fill K.length (arg.at a.bigOf).kinds.length own c = .con c by simp [fill, hc], List.map_map]
  refine congrArg (fun as => some (Ty.typ (Ty.app c (Ty.list as)))) (List.map_congr_left fun t ht' => ?_)
  have hi : ix t < (arg.at a.bigOf).kinds.length := by
    have := (List.getElem?_eq_some_iff.mp (kinds_small (kinds_types (List.getElem?_eq_some_iff.mp (hix t ht')).1))).1; exact this
  simp only [Function.comp, Ty.subst, fill, show ¬ K.length + ix t < K.length by omega, show K.length + ix t < K.length + (arg.at a.bigOf).kinds.length by omega, ite_true, ite_false]
  congr 1; omega

/-- **Same argument types, same abstract type**: two calls of a pure functor with arguments that have the same types `ts` give results with the same type `u`. -/
theorem pure_same {f u : String} {ts : List String} {arg : SigF} {us : List String} {fields : WTy} {D Γ a a' d d' : Den} {ns ns' : List Kind} {c : Nat} (hD : D.conV [pureName f u] = some (.lam (ts.length - 1) (.app c (.ids (ts.length - 1)))))
    (hc : c < K.length) (ht : ∀ t ∈ ts, t ∈ arg.sig.types) (hu : u ∈ us) (hF : (Den.fct arg (.any (pureRes f ts us fields)) (.bind D Γ)).WF K) (ha : a.WF K) (ha' : a'.WF K) {r r' : Ty} {τ : String → Ty}
    (hr : a.IsMod r a.bigOf) (hr' : a'.IsMod r' a'.bigOf) (hτ : ∀ t ∈ ts, r.look t = some (.typ (τ t))) (hτ' : ∀ t ∈ ts, r'.look t = some (.typ (τ t)))
    (h : Call Typing (.fct arg (.any (pureRes f ts us fields)) (.bind D Γ)) K a ns d) (h' : Call Typing (.fct arg (.any (pureRes f ts us fields)) (.bind D Γ)) K a' ns' d') :
    ∃ q q', d = .sm (.rcd q) ∧ d' = .sm (.rcd q') ∧ q.look u = some (.typ (.app c (.list (ts.map τ)))) ∧ q'.look u = q.look u := by
  have one : ∀ {a d : Den} {ns : List Kind} {r : Ty}, a.WF K → a.IsMod r a.bigOf → (∀ t ∈ ts, r.look t = some (.typ (τ t))) → Call Typing (.fct arg (.any (pureRes f ts us fields)) (.bind D Γ)) K a ns d →
      ∃ q, d = .sm (.rcd q) ∧ q.look u = some (.typ (.app c (.list (ts.map τ)))) := fun {a d ns r} ha hr hτ h => by
    obtain ⟨_, τ', r₀, q, h₁, h₂, h₃, h₄⟩ := pure_call hD hc ht hu hF ha h
    have e : r₀ = r := by
      generalize a.bigOf = b at h₁ hr
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, hn⟩ <;> rcases hr with ⟨h, h'⟩ | ⟨h, _⟩ <;> cases h <;> rfl
    subst e
    have e : ts.map τ' = ts.map τ := List.map_congr_left fun t ht' => by
      rcases h₂ t ht' with h₂ | h₂
      · rw [hτ t ht'] at h₂; exact (Ty.typ.inj (Option.some.inj h₂)).symm
      · have := hτ t ht'; rw [look_of_WF (hr.wf.mp ha).1 h₂] at this; cases this
    rw [e] at h₄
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
def Mk : ExpF := pureSeal (.fn sigTF mkBody) "f" ["t"] sigTF ["u"] [.rcd (.cons "x" (.bv 0 0) .nil)] (.cons "w" (.own 0) (.cons "get" (.arr (.own 0) tX) .nil))
def mkSig : SigF := pureSig "f" ["t"] sigTF ["u"] (.cons "w" (.own 0) (.cons "get" (.arr (.own 0) tX) .nil)) (.base ⟨[], .nil, none⟩)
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
#guard run (.app (.fn mkSig (two mInt mInt)) (.ext (.ext .emp "f.u" (.tcon 0 (.rcd (.cons "x" (.bv 0 0) .nil)))) "f" (.fn sigTF mkBody))) = "int"
#guard run (.fn mkSig (two mInt mBool)) = "no type"
-- An open type next to a pure functor: `id id` may get the type `f.u X.t`.
#guard run (.let_ Mk (.let_ (.fn sigTF (.let_ (.app (.dot (.var 1) "f") (.var 0)) (.ext (.ext .emp "A" (.var 0)) "g" ididF))) (.let_ (.app (.var 0) mInt) (.app (.dot (.var 0) "g") (.dot (.dot (.var 0) "A") "w"))))) = "new 1. (t0 int)"
-- The type of the result must be the one that was given: `f.u a = {y : a}` does not fit.
#guard run (pureSeal (.fn sigTF mkBody) "f" ["t"] sigTF ["u"] [.rcd (.cons "y" (.bv 0 0) .nil)] (.cons "w" (.own 0) .nil)) = "no type"
-- A pure functor may make cells. Each call makes its own, of a shared abstract type: `{type u = references to X.t; w = ref X.v; get = fun r => !r}`.
def mkCell : ExpF := pureSeal (.fn sigTF (.ext (.ext (.ext .emp "u" (.typ (.rcd (.cons "get" (.arr (.rcd .nil) tX) (.cons "set" (.arr tX (.rcd .nil)) .nil))))) "w" (.ref (.dot (.var 0) "v"))) "get" (.lam (get (.var 0)))))
  "f" ["t"] sigTF ["u"] [.rcd (.cons "get" (.arr (.rcd .nil) (.bv 0 0)) (.cons "set" (.arr (.bv 0 0) (.rcd .nil)) .nil))] (.cons "w" (.own 0) (.cons "get" (.arr (.own 0) tX) .nil))
#guard run (.let_ mkCell (two mInt mInt)) = "new 1. int"
#guard result (.let_ mkCell (two mInt mInt)) = "int (2 cells)"

-- With two types: `Map : (X : {type key; type value; k : key; v : value}) => {type map; one : map; key : map -> X.key; get : map -> X.value}`, a map with one entry.
def sigKV : SigF := .base ⟨["key", "value"], .cons "k" (.own 0) (.cons "v" (.own 1) .nil), none⟩
def mapFields : WTy := .cons "one" (.own 0) (.cons "key" (.arr (.own 0) (.path 0 ["key"])) (.cons "get" (.arr (.own 0) (.path 0 ["value"])) .nil))
def mapBody : ExpF := .ext (.ext (.ext (.ext .emp "map" (.typ (.rcd (.cons "a" (.path 0 ["key"]) (.cons "b" (.path 0 ["value"]) .nil)))))
  "one" (.ext (.ext .emp "a" (.dot (.var 0) "k")) "b" (.dot (.var 0) "v"))) "key" (.lam (.dot (.var 0) "a"))) "get" (.lam (.dot (.var 0) "b"))
/-- `map key value = {a : key; b : value}` -/
def Map : ExpF := pureSeal (.fn sigKV mapBody) "f" ["key", "value"] sigKV ["map"] [.rcd (.cons "a" (.bv 1 0) (.cons "b" (.bv 1 1) .nil))] mapFields
def kv (k v : WTy × ExpF) : ExpF := .ext (.ext (.ext (.ext .emp "key" (.typ k.1)) "value" (.typ v.1)) "k" k.2) "v" v.2
def int' : WTy × ExpF := (.int, .int)
def bool' : WTy × ExpF := (.bool, .bool)
#guard run Map = "new 1. {} + {f.map : type a b => (t0 a b); f : functor}"
/-- `let A = Map a in let B = Map b in A.get B.one` -/
def maps (a b : ExpF) : ExpF := .let_ Map (.let_ (.app (.dot (.var 0) "f") a) (.let_ (.app (.dot (.var 1) "f") b) (.app (.dot (.var 1) "get") (.dot (.var 0) "one"))))
-- The abstract type depends on both types, and on their order.
#guard run (maps (kv int' bool') (kv int' bool')) = "new 1. bool"
#guard result (maps (kv int' bool') (kv int' bool')) = "bool (0 cells)"
#guard run (maps (kv int' bool') (kv int' int')) = "no type"
#guard run (maps (kv int' bool') (kv bool' bool')) = "no type"
#guard run (maps (kv int' bool') (kv bool' int')) = "no type"
#guard run (.let_ Map (.dot (.app (.dot (.var 0) "f") (kv int' bool')) "one")) = "new 1. (t0 int bool)"
-- What a map is stays hidden, and a wrong definition is rejected: `map key value = {a : value; b : key}`.
#guard run (.let_ Map (.dot (.dot (.app (.dot (.var 0) "f") (kv int' bool')) "one") "a")) = "no type"
#guard run (pureSeal (.fn sigKV mapBody) "f" ["key", "value"] sigKV ["map"] [.rcd (.cons "a" (.bv 1 1) (.cons "b" (.bv 1 0) .nil))] mapFields) = "no type"

end Examples

end OneML.Principal
