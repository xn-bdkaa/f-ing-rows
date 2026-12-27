import OneML.ExamplesPrincipal

/-!
# The rest of an earlier parameter, and why a rest is all of the rest

`{...X}` in a signature stands for the fields of the module `X` that its signature does not name (`WTy.same`). With it, two programs of the paper can be written:

* `F (X : {...}) = {f = fun (Y : {...X}) => 1; g = X}`, called with `{a = 1; b = 2}`. If a call may drop fields of the argument, no type describes all results
  (`no_best_drop`). A rest that is all of the rest leaves one (`one_rest`).
* the same `F`, called with `{id = fun x => x}`. If the field may be polymorphic or not, there are two results, and each allows a use that the other forbids.
  In this language the program says which one it is, so these are two programs.

A signature that ends in `...X` drops nothing either. Otherwise `fun y => f y`, where `X` is a parameter, could take a `y` with any other field besides the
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

/-- **If a call may drop fields of the argument, no type with unknowns has the possible types of `F {a = 1; b = 2}` as its instances.** Here a type is best if all its
instances are types of the program, and all types of the program are instances of it. -/
theorem no_best_drop : ¬ ∃ (U : Unks) (t : Ty), PWF U [] t .ty ∧ (∀ θ, Sol U θ → FResult anyRest.Drops (t.fillIn θ)) ∧ ∀ T, FResult anyRest.Drops T → ∃ θ, Sol U θ ∧ t.fillIn θ = T := by
  rintro ⟨U, t, hw, sound, all⟩
  have sound := fun θ hθ => drop_rest.mp (sound θ hθ)
  -- the argument can keep both fields, or `a` only
  obtain ⟨θ₁, h₁, e₁⟩ := all (fgT (.cons "a" .int (.cons "b" .int .nil))) (drop_rest.mpr ⟨_, wf_ab, fun _ _ h => h, rfl⟩)
  obtain ⟨θ₂, h₂, e₂⟩ := all (fgT (.cons "a" .int .nil)) (drop_rest.mpr ⟨_, wf_a, fun l u h => by
    by_cases e : l = "a"
    · subst e; exact h
    · simp [look, e] at h, rfl⟩)
  obtain ⟨r, rfl, hr⟩ := is_record h₁ hw fun θ hθ => by obtain ⟨_, _, _, e⟩ := sound θ hθ; exact ⟨_, e⟩
  have hg : ∀ θ, Sol U θ → ∃ ρ : Ty, (∀ u, ρ.look "b" = some u → u = .int) ∧ (r.fillIn θ).look "g" = some (.rcd ρ) := fun θ hθ => by
    obtain ⟨ρ, _, h, e⟩ := sound θ hθ
    refine ⟨ρ, fun u hu => by simpa [look, eq_comm] using h "b" u hu, ?_⟩
    rw [Ty.rcd.inj e]; rfl
  obtain ⟨a, ha, h⟩ := (field_or (l := "g") h₁ hr).resolve_right fun ⟨θ, hθ, h⟩ => by obtain ⟨_, _, h'⟩ := hg θ hθ; rw [h] at h'; cases h'
  obtain ⟨ρ, rfl, hρ⟩ := is_record h₁ ha fun θ hθ => by obtain ⟨ρ, _, h'⟩ := hg θ hθ; rw [h θ hθ] at h'; exact ⟨ρ, Option.some.inj h'⟩
  have at₁ := h θ₁ h₁; rw [show r.fillIn θ₁ = _ from Ty.rcd.inj e₁] at at₁
  have at₂ := h θ₂ h₂; rw [show r.fillIn θ₂ = _ from Ty.rcd.inj e₂] at at₂
  have at₁ : ρ.fillIn θ₁ = .cons "a" .int (.cons "b" .int .nil) := (Ty.rcd.inj (Option.some.inj at₁)).symm
  have at₂ : ρ.fillIn θ₂ = .cons "a" .int .nil := (Ty.rcd.inj (Option.some.inj at₂)).symm
  obtain ⟨k, ⟨ls', hk⟩, h₃, h₄⟩ := from_unknown (θ₁ := θ₁) (θ₂ := θ₂) (b := "b") (u := .int) hρ (by rw [at₂]; rfl) (by rw [at₁]; rfl)
  -- so the unknown could also stand for `b : bool`
  let θ : Nat → Ty := fun i => if i = k then .cons "b" .bool .nil else θ₁ i
  have hθ : Sol U θ := fun i => by
    by_cases e : i = k
    · subst e
      have h₅ := h₁ i
      simp only [θ, ite_true]; rw [hk] at h₅ ⊢
      refine ⟨fun hb => ?_, trivial, trivial, trivial⟩
      rw [look_of_WF h₅ hb] at h₃; cases h₃
    · simp only [θ, e, ite_false]; exact h₁ i
  obtain ⟨ρ', h₆, h₇⟩ := hg θ hθ
  rw [h θ hθ] at h₇
  cases h₆ .bool (by rw [← Ty.rcd.inj (Option.some.inj h₇)]; exact h₄ θ .bool (by simp [θ, look]))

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
-- Inside `F`, the function takes `X`, but not `X` with one more field, although nothing is known about `X`.
def inF (e : ExpF) : ExpF := .fn (.base ⟨[], .nil, some ["a"]⟩) (.let_ (.fn (sigSame 0) .int) e)
#guard run (.app (inF (.app (.var 0) (.var 1))) (one "b")) = "int"
#guard run (.app (inF (.app (.var 0) (.ext (.var 1) "a" .int))) (one "b")) = "no type"
-- `fun y => f y` has one type.
#guard run (.app (inF (.lam (.app (.var 1) (.var 0)))) (one "b")) = "({b : int} -> int)"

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
