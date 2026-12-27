import OneML.ExamplesPrincipal

/-!
# The rest of an earlier parameter, and why a rest is all of the rest

`{...X}` in a signature stands for the fields of the module `X` that its signature does not name (`WTy.same`). With it, two programs of the paper can be written:

* `F (X : {...}) = {f = fun (Y : {...X}) => 1; g = X}`, called with `{a = 1; b = 2}`. If a call may drop fields of the argument, no type allows all uses
  (`no_best_drop`). A rest that is all of the rest leaves one (`one_rest`).
* the same `F`, called with `{id = fun x => x}`. If the field may be polymorphic or not, there are two results, and each allows a use that the other forbids.
  In this language the program says which one it is, so these are two programs.

A signature that ends in `...X` drops no small field either. Otherwise `fun y => f y`, where `X` is a parameter, could take a `y` with any other field besides the
rest of `X`, and a row has only one rest to say this with.
-/

namespace OneML.Principal

open Ty

/-! ## If fields may be dropped -/

/-- `s` is matched after some fields of the module are dropped. -/
def Sig.Drops (s : Sig) (K : List Kind) (Γ : Env) (a : Ty) (own : Nat → Ty) : Prop :=
  ∃ r r', a = .rcd r ∧ r'.WF K (.row []) ∧ (∀ l u, r'.look l = some u → r.look l = some u) ∧ s.Match K Γ (.rcd r') own

/-- `{...}` -/
def anyRest : Sig := ⟨[], .nil, some []⟩

/-- `{f : {...X} -> int; g : {...X}}` -/
def fgSig : Sig := ⟨[], .cons "f" (.arr (.rcd (.same 0 [])) .int) (.cons "g" (.rcd (.same 0 [])) .nil), none⟩

/-- `{a = 1; b = 2}` has this type. -/
def abT : Ty := .rcd (.cons "a" .int (.cons "b" .int .nil))

/-- `F {a = 1; b = 2}` has type `t`, where `F : (X : {...}) -> {f : {...X} -> int; g : {...X}}`, and `M` says how an argument matches `{...}`. -/
def FResult (M : List Kind → Env → Ty → (Nat → Ty) → Prop) (t : Ty) : Prop :=
  ∃ own ρ, M [] [] abT own ∧ anyRest.Self [] [] own (.rcd ρ) ∧ fgSig.Self [] (envOf (.bind (.sm (.rcd ρ)) .nil)) own t

def fgT (ρ : Ty) : Ty := .rcd (.cons "f" (.arr (.rcd ρ) .int) (.cons "g" (.rcd ρ) .nil))

theorem fg_self {ρ t : Ty} {own : Nat → Ty} : fgSig.Self [] (envOf (.bind (.sm (.rcd ρ)) .nil)) own t ↔ t = fgT ρ := by
  have rest : ∀ u, RestIs [] (envOf (.bind (.sm (.rcd ρ)) .nil)) 0 [] u ↔ u = ρ := fun u => by
    constructor
    · rintro ⟨_, S, C, r, h₁, h₂, _, e⟩
      have := envOf_get h₁ h₂
      cases this; rw [e, without_nil]
    · rintro rfl; exact ⟨by simp, _, _, u, rfl, rfl, by simp, (without_nil _).symm⟩
  constructor
  · rintro ⟨r, ⟨_, _, e, ⟨_, _, e₁, ⟨_, e₂, h₂⟩, h₃⟩, _, _, e₄, ⟨_, e₅, h₅⟩, h₆⟩, rfl⟩
    cases (show _ = _ from h₃); cases (show _ = _ from h₆); cases (rest _).mp h₂; cases (rest _).mp h₅
    subst e e₁ e₂ e₄ e₅; rfl
  · rintro rfl
    exact ⟨_, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, rfl, (rest _).mpr rfl⟩, rfl⟩, _, _, rfl, ⟨_, rfl, (rest _).mpr rfl⟩, rfl⟩, rfl⟩

theorem any_self {ρ : Ty} {own : Nat → Ty} : anyRest.Self [] [] own (.rcd ρ) ↔ ρ = own 0 :=
  ⟨fun ⟨_, h, e⟩ => by cases e; exact h, fun h => ⟨_, h, rfl⟩⟩

private theorem wf_a : (Ty.cons "a" .int .nil).WF [] (.row []) := ⟨by simp, trivial, trivial, trivial⟩
private theorem wf_ab : (Ty.cons "a" .int (.cons "b" .int .nil)).WF [] (.row []) := ⟨by simp, trivial, ⟨by simp, trivial, trivial, trivial⟩, by show "a" < "b"; decide⟩

/-- **A rest that is all of the rest gives one type.** -/
theorem one_rest {t : Ty} : FResult anyRest.Match t ↔ t = fgT (.cons "a" .int (.cons "b" .int .nil)) := by
  constructor
  · rintro ⟨own, ρ, ⟨r, e, _, _, h, _⟩, h₂, h₃⟩
    cases e
    rw [fg_self.mp h₃, any_self.mp h₂]; exact congrArg fgT ((h [] rfl).1.trans (without_nil _))
  · rintro rfl
    refine ⟨fun _ => .cons "a" .int (.cons "b" .int .nil), _, ⟨_, rfl, fun i l h => by simp [anyRest] at h, trivial, fun ls h => ⟨(without_nil _).symm, ?_⟩, fun _ _ h => by cases h⟩,
      any_self.mpr rfl, fg_self.mpr rfl⟩
    cases h; exact wf_ab

/-- With dropping, the rest can be any part of the argument. -/
theorem drop_rest {t : Ty} : FResult anyRest.Drops t ↔ ∃ ρ : Ty, ρ.WF [] (.row []) ∧ (∀ l u, ρ.look l = some u → (Ty.cons "a" .int (.cons "b" .int .nil)).look l = some u) ∧ t = fgT ρ := by
  constructor
  · rintro ⟨own, ρ, ⟨_, r, e, hw, hs, _, e', _, _, h, _⟩, h₂, h₃⟩
    cases e; cases e'
    have e : ρ = r := (any_self.mp h₂).trans ((h [] rfl).1.trans (without_nil _))
    subst e; exact ⟨ρ, hw, hs, fg_self.mp h₃⟩
  · rintro ⟨ρ, hw, hs, rfl⟩
    exact ⟨fun _ => ρ, ρ, ⟨_, ρ, rfl, hw, hs, _, rfl, fun i l h => by simp [anyRest] at h, trivial, fun ls h => ⟨(without_nil _).symm, by cases h; show (ρ.without []).WF [] (.row []); rw [without_nil]; exact hw⟩, fun _ _ h => by cases h⟩,
      any_self.mpr rfl, fg_self.mpr rfl⟩

/-- A field that only one instance of a row has comes from an unknown at the end of the row. -/
theorem from_unknown {U : Unks} {K : List Kind} {θ₁ θ₂ : Nat → Ty} {b : String} {u : Ty} : ∀ {r : Ty} {ls : List String}, PWF U K r (.row ls) → (r.fillIn θ₂).look b = none → (r.fillIn θ₁).look b = some u →
    ∃ k, (∃ ls', (U k).2 = .row ls') ∧ (θ₁ k).look b = some u ∧ ∀ (θ' : Nat → Ty) (v : Ty), (θ' k).look b = some v → (r.fillIn θ').look b = some v
  | .nil, _, _, _, h => by cases h
  | .con _, _, _, _, h => by cases h
  | .unk k, ls, h, _, h' => by
    refine ⟨k, ?_, h', fun _ _ h => h⟩
    have := h.2
    cases e : (U k).2 with
    | row ls' => exact ⟨ls', rfl⟩
    | _ => rw [e] at this; exact this.elim
  | .cons l a r, ls, h, h₂, h₁ => by
    have hne : b ≠ l := by
      rintro rfl
      have := look_insert_isSome' b (a.fillIn θ₂) (r.fillIn θ₂)
      rw [show ((Ty.cons b a r).fillIn θ₂) = (r.fillIn θ₂).insert b (a.fillIn θ₂) from rfl] at h₂
      rw [h₂] at this; cases this
    have e : ∀ θ, ((Ty.cons l a r).fillIn θ).look b = (r.fillIn θ).look b := fun θ => look_insert_ne hne _ _
    rw [e] at h₁ h₂
    obtain ⟨k, h₃, h₄, h₅⟩ := from_unknown h.2.2 h₂ h₁
    exact ⟨k, h₃, h₄, fun θ' v h => by rw [e]; exact h₅ θ' v h⟩

/-- A field of an instance: either it is there in every instance, or it comes from an unknown and is not there when the unknown stands for no fields. -/
theorem field_or {U : Unks} {K : List Kind} {l : String} {θ₁ : Nat → Ty} (h₁ : Sol U θ₁) : ∀ {r : Ty} {ls : List String}, PWF U K r (.row ls) →
    (∃ a, PWF U K a .ty ∧ ∀ θ, Sol U θ → (r.fillIn θ).look l = some (a.fillIn θ)) ∨ ∃ θ, Sol U θ ∧ (r.fillIn θ).look l = none
  | .nil, _, _ => .inr ⟨θ₁, h₁, rfl⟩
  | .con _, _, _ => .inr ⟨θ₁, h₁, rfl⟩
  | .unk k, ls, h => by
    refine .inr ⟨fun i => if i = k then .nil else θ₁ i, fun i => ?_, by simp [fillIn, look]⟩
    by_cases e : i = k
    · subst e
      have := h.2
      simp only [ite_true]
      cases e : (U i).2 with
      | row ls' => trivial
      | _ => rw [e] at this; exact this.elim
    · simp only [e, ite_false]; exact h₁ i
  | .cons m a r, ls, h => by
    by_cases e : l = m
    · subst e
      exact .inl ⟨a, h.2.1, fun θ hθ => look_insert (look_of_WF (fillIn_WF hθ h.2.2) List.mem_cons_self) ⟩
    · have e' : ∀ θ, ((Ty.cons m a r).fillIn θ).look l = (r.fillIn θ).look l := fun θ => look_insert_ne e _ _
      exact (field_or h₁ h.2.2).imp (fun h => h.imp fun a h => ⟨h.1, fun θ hθ => by rw [e']; exact h.2 θ hθ⟩) fun h => h.imp fun θ h => ⟨h.1, by rw [e']; exact h.2⟩

/-- A type whose instances are all records is written as a record. -/
theorem is_record {U : Unks} {K : List Kind} {t : Ty} {θ₁ : Nat → Ty} (h₁ : Sol U θ₁) (hw : PWF U K t .ty) (h : ∀ θ, Sol U θ → ∃ r, t.fillIn θ = .rcd r) : ∃ r, t = .rcd r ∧ PWF U K r (.row []) := by
  cases t with
  | rcd r => exact ⟨r, rfl, hw⟩
  | unk k =>
    obtain ⟨r, e⟩ := h (fun i => if i = k then .int else θ₁ i) fun i => by
      by_cases e : i = k
      · subst e
        have := hw.2
        simp only [ite_true]
        cases e : (U i).2 with
        | ty => trivial
        | _ => rw [e] at this; exact this.elim
      · simp only [e, ite_false]; exact h₁ i
    simp [fillIn] at e
  | cons _ _ _ => exact hw.elim
  | _ => obtain ⟨_, e⟩ := h θ₁ h₁; simp [fillIn] at e

/-- What a value of the first type can be used as, if fields can be dropped at every use: a record with fewer fields, a function that takes more and gives less. -/
inductive Below : Ty → Ty → Prop where
  | refl (t : Ty) : Below t t
  | arr {a a' b b' : Ty} (h : Below a' a) (h' : Below b b') : Below (.arr a b) (.arr a' b')
  | rcd {r r' : Ty} (g : String → Ty) (h : ∀ l u, r'.look l = some u → r.look l = some (g l)) (h' : ∀ l u, r'.look l = some u → Below (g l) u) : Below (.rcd r) (.rcd r')

theorem Below.field {r r' : Ty} (h : Below (.rcd r) (.rcd r')) {l : String} {u : Ty} (hu : r'.look l = some u) : ∃ u₀, r.look l = some u₀ ∧ Below u₀ u := by
  cases h with
  | refl => exact ⟨u, hu, .refl _⟩
  | rcd g h h' => exact ⟨_, h l u hu, h' l u hu⟩

theorem Below.arg {a a' b b' : Ty} (h : Below (.arr a b) (.arr a' b')) : Below a' a := by
  cases h with
  | refl => exact .refl _
  | arr h _ => exact h

/-- `{g : {b : int}}`: the use `r.g.b` -/
def useG : Ty := .rcd (.cons "g" (.rcd (.cons "b" .int .nil)) .nil)
/-- `{f : {a : int} -> int}`: the use `r.f {a = 1}` -/
def useF : Ty := .rcd (.cons "f" (.arr (.rcd (.cons "a" .int .nil)) .int) .nil)

/-- **If a call may drop fields of the argument, `F {a = 1; b = 2}` has no best type.** Let `t` be a type with unknowns, all of whose instances are types of the program. Then no two
instances of `t` allow the uses `r.g.b` and `r.f {a = 1}`. -/
theorem no_best_drop {U : Unks} {t : Ty} {θ₁ θ₂ : Nat → Ty} (hw : PWF U [] t .ty) (sound : ∀ θ, Sol U θ → FResult anyRest.Drops (t.fillIn θ)) (h₁ : Sol U θ₁) (h₂ : Sol U θ₂)
    (use₁ : Below (t.fillIn θ₁) useG) (use₂ : Below (t.fillIn θ₂) useF) : False := by
  have sound := fun θ hθ => drop_rest.mp (sound θ hθ)
  obtain ⟨r, rfl, hr⟩ := is_record h₁ hw fun θ hθ => by obtain ⟨_, _, _, e⟩ := sound θ hθ; exact ⟨_, e⟩
  -- what is in the field `g`, and in the argument of `f`
  have hg : ∀ θ, Sol U θ → ∃ ρ : Ty, (∀ u, ρ.look "b" = some u → u = .int) ∧ (r.fillIn θ).look "g" = some (.rcd ρ) ∧ (r.fillIn θ).look "f" = some (.arr (.rcd ρ) .int) := fun θ hθ => by
    obtain ⟨ρ, _, h, e⟩ := sound θ hθ
    refine ⟨ρ, fun u hu => by simpa [look, eq_comm] using h "b" u hu, ?_⟩
    rw [Ty.rcd.inj e]; exact ⟨rfl, rfl⟩
  obtain ⟨a, ha, h⟩ := (field_or (l := "g") h₁ hr).resolve_right fun ⟨θ, hθ, h⟩ => by obtain ⟨_, _, h', _⟩ := hg θ hθ; rw [h] at h'; cases h'
  obtain ⟨ρ, rfl, hρ⟩ := is_record h₁ ha fun θ hθ => by obtain ⟨ρ, _, h', _⟩ := hg θ hθ; rw [h θ hθ] at h'; exact ⟨ρ, Option.some.inj h'⟩
  -- the first use needs `b` in the rest
  have at₁ : ∃ u, (ρ.fillIn θ₁).look "b" = some u := by
    obtain ⟨u₀, e, h₃⟩ := Below.field use₁ (l := "g") rfl
    rw [h θ₁ h₁] at e; cases e
    obtain ⟨u, e, _⟩ := h₃.field (l := "b") rfl; exact ⟨u, e⟩
  -- the second use needs a rest without `b`
  have at₂ : (ρ.fillIn θ₂).look "b" = none := by
    obtain ⟨u₀, e, h₃⟩ := Below.field use₂ (l := "f") rfl
    obtain ⟨ρ₂, _, e₂, e₃⟩ := hg θ₂ h₂
    rw [e₃] at e; cases e
    rw [h θ₂ h₂] at e₂; cases e₂
    cases hb : (ρ.fillIn θ₂).look "b" with
    | none => rfl
    | some u => obtain ⟨_, e, _⟩ := h₃.arg.field hb; simp [look] at e
  obtain ⟨u, at₁⟩ := at₁
  obtain ⟨k, ⟨ls', hk⟩, h₃, h₄⟩ := from_unknown hρ at₂ at₁
  -- so `b` comes from an unknown, which could also stand for `b : bool`
  let θ : Nat → Ty := fun i => if i = k then .cons "b" .bool .nil else θ₁ i
  have hθ : Sol U θ := fun i => by
    by_cases e : i = k
    · subst e
      have h₅ := h₁ i
      simp only [θ, ite_true]; rw [hk] at h₅ ⊢
      refine ⟨fun hb => ?_, trivial, trivial, trivial⟩
      rw [look_of_WF h₅ hb] at h₃; cases h₃
    · simp only [θ, e, ite_false]; exact h₁ i
  obtain ⟨ρ', h₆, h₇, _⟩ := hg θ hθ
  rw [h θ hθ] at h₇
  cases h₆ .bool (by rw [← Ty.rcd.inj (Option.some.inj h₇)]; exact h₄ θ .bool (by simp [θ, look]))

/-- Each of the two uses alone is allowed by a type of the program. -/
theorem drop_uses : (∃ t, FResult anyRest.Drops t ∧ Below t useG) ∧ ∃ t, FResult anyRest.Drops t ∧ Below t useF := by
  refine ⟨⟨_, drop_rest.mpr ⟨_, wf_ab, fun _ _ h => h, rfl⟩, .rcd (fun _ => .rcd (.cons "a" .int (.cons "b" .int .nil))) (fun l u h => ?_) fun l u h => ?_⟩,
    ⟨_, drop_rest.mpr ⟨_, wf_a, fun l u h => ?_, rfl⟩, .rcd (fun _ => .arr (.rcd (.cons "a" .int .nil)) .int) (fun l u h => ?_) fun l u h => ?_⟩⟩
  all_goals simp only [look] at h
  · split at h
    · next e => subst e; rfl
    · cases h
  · split at h
    · cases h
      refine .rcd (fun _ => .int) (fun l u h => ?_) fun l u h => ?_ <;> simp only [look] at h <;> split at h
      · next e => subst e; rfl
      · cases h
      · cases h; exact .refl _
      · cases h
    · cases h
  · split at h
    · next e => subst e; exact h
    · cases h
  · split at h
    · next e => subst e; rfl
    · cases h
  · split at h
    · cases h; exact .refl _
    · cases h

/-- Dropping alone does no harm: the types of `(fun (X : {...}) => X) {a = 1; b = 2}` have a best one, which allows every use that some type allows. -/
theorem best_id {ρ : Ty} (h : ∀ l u, ρ.look l = some u → (Ty.cons "a" .int (.cons "b" .int .nil)).look l = some u) : Below abT (.rcd ρ) :=
  .rcd (fun l => ((Ty.cons "a" .int (.cons "b" .int .nil)).look l).getD .int) (fun l u hu => by rw [h l u hu]; rfl) fun l u hu => by rw [h l u hu]; exact .refl _

/-! ## The same programs in the language, and what the algorithm finds -/

namespace Examples

/-- `{...X}`, where `X` is name `x` -/
def sigSame (x : Nat) : SigF := .base ⟨[], .same x [], none⟩
/-- `F (X : {... \ ls}) = {f = fun (Y : {...X}) => 1; g = X}` -/
def FG (ls : List String) : ExpF := .fn (.base ⟨[], .nil, some ls⟩) (.ext (.ext .emp "g" (.var 0)) "f" (.fn (sigSame 0) .int))
def one (l : String) (e : ExpF := .int) : ExpF := .ext .emp l e
def ab : ExpF := .ext (one "a") "b" .int
def callF (a b : ExpF) : ExpF := .let_ (.app (FG []) a) (.app (.dot (.var 0) "f") b)

#guard run (.dot (.app (FG []) ab) "g") = "{a : int; b : int}"
#guard run (callF ab ab) = "int"
#guard result (callF ab ab) = "int (0 cells)"
-- no field less, no field more, and at these types
#guard run (callF ab (one "a")) = "no type"
#guard run (callF (one "a") ab) = "no type"
#guard run (callF (one "a") (one "a" .bool)) = "no type"
-- Inside `F`, the function takes `X`, but not `X` with one more small field, although nothing is known about `X`.
def inF (e : ExpF) : ExpF := .fn (.base ⟨[], .nil, some ["a"]⟩) (.let_ (.fn (sigSame 0) .int) e)
#guard run (.app (inF (.app (.var 0) (.var 1))) (one "b")) = "int"
#guard run (.app (inF (.app (.var 0) (.ext (.var 1) "a" .int))) (one "b")) = "no type"
-- `fun y => f y` has one type.
#guard run (.app (inF (.lam (.app (.var 1) (.var 0)))) (one "b")) = "({b : int} -> int)"

-- Large fields that a signature does not name are ignored, here as for other signatures.
#guard run (callF ab (.extP ab "id" (.lam (.var 0)))) = "int"

/-- `H (X : {v : int; ... \ ls}) (Y : {w : int; ...X}) = Y` -/
def H (ls : List String) : ExpF := .fn (.base ⟨[], .cons "v" .int .nil, some ls⟩) (.fn (.base ⟨[], .cons "w" .int (.same 0 ["v"]), none⟩) (.var 0))
#guard run (.app (.app (H ["w"]) (.ext (one "v") "b" .bool)) (.ext (one "w") "b" .bool)) = "{b : bool; w : int}"
-- It must be known that the rest of `X` has no `w`.
#guard run (H []) = "no type"
#guard run (.app (.app (H ["w"]) (.ext (one "v") "b" .bool)) (.ext (one "v") "b" .bool)) = "no type"

/-! A field that holds a value: `F {id = fun x => x}`. -/

/-- The argument with a field of one type, and with a polymorphic field -/
def id₁ : ExpF := .ext .emp "id" (.lam (.var 0))
def FL : ExpF := .fn (.large [] .nil []) (.ext (.ext .emp "g" (.var 0)) "f" (.fn (sigSame 0) .int))
def withF (a e : ExpF) : ExpF := .let_ (.app FL a) e
/-- `fun x => x`, on integers only -/
def idInt : ExpF := .app (.lam (.var 0)) (.lam .int)
-- one type: `f` takes a module with a function on integers, and `g.id` cannot be used at two types
#guard run (withF id₁ (.app (.dot (.var 0) "f") (one "id" (.lam .int)))) = "int"
#guard run (withF id₁ (useId (.dot (.var 0) "g"))) = "no type"
-- a polymorphic field: the other way round
#guard run (withF idM (.app (.dot (.var 0) "f") (one "id" (.lam .int)))) = "no type"
#guard run (withF idM (useId (.dot (.var 0) "g"))) = "{b : bool; n : int}"
-- `{...X}` asks for the small fields of the rest only, and here there is none.
#guard run (withF idM (.app (.dot (.var 0) "f") .emp)) = "int"

end Examples

end OneML.Principal
