import OneML.RestFree

/-!
# OneML: programs without a best type (`docs/inference.md`)

With subtyping at every use of a variable, rests do not give type inference most general types. The smallest case:

    h    : ({b : int} -> int) -> int
    both = fun x => {y = h x; z = x}

`both` can be used as if `x` had type `{} -> int`, and as if it had type `{b : int} -> int`. No type for `x` allows
both uses, not even one with type variables and rests that are filled in differently for each use (`no_best_type`).
What a rest says is "and other fields"; what is needed here is "`b`, or nothing".
-/

namespace OneML

/-- `{b : int}` -/
private def recB : STy := .str (.cons "b" .int .nil)
/-- `σ -> int` -/
private def toInt (s : STy) : STy := .fn [] s (.ex [] .int)

theorem SubR.rest_eq {Γ : KCtx} {r : Row} {j : Nat} : ∀ {r' : Row}, SubR Γ r r' → r'.rest = some j → r.rest = some j
  | _, .nil, h => by simp [Row.rest] at h
  | .cons _ _ _, .cons _ _ h', h => SubR.rest_eq h' h
  | _, .rest hj, h => by simp only [Row.rest, Tail.rest, Option.some.injEq] at h; subst h; exact hj
  | .tail (.nest _), .nest h', h => SubR.rest_eq h' h

/-- What `{b : int}` fits is a closed record, whose labels do not change when variables are filled in. -/
private theorem shape {Γ : KCtx} {s : STy} (h : Sub Γ recB s) : ∃ r, s = .str r ∧ r.rest = none := by
  cases h with
  | @str _ _ r h =>
    refine ⟨r, rfl, ?_⟩
    cases hr : r.rest with
    | none => rfl
    | some j => have := h.rest_eq hr; simp [Row.rest] at this

/-- Let `σ` be small, with any type variables and rests, such that `x : σ -> int` can be passed to `h`. Then no two
ways to fill them in, `θ₀` and `θ₁`, make the first instance usable on `{}` and let the second one take a function
that needs `b`. -/
theorem no_best_type {Γ Δ₀ Δ₁ : KCtx} {s : STy} {θ₀ θ₁ : Subst} (fs : s.Fine Γ) (v₁ : θ₁.Valid Γ Δ₁)
    (body : Sub Γ (toInt s) (toInt recB)) (use₀ : Sub Δ₀ ((toInt s).subst θ₀) (toInt (.str .nil)))
    (use₁ : Sub Δ₁ (toInt recB) ((toInt s).subst θ₁)) : False := by
  have dom : ∀ {Δ : KCtx} {a b : STy}, Sub Δ (toInt a) (toInt b) → Sub Δ b a := by
    intro Δ a b h
    cases h with
    | fn w _ h _ => simp only [List.length_nil, STy.inst_nil, List.nil_append] at h; exact h
  have e : ∀ θ : Subst, (toInt s).subst θ = toInt (s.subst θ) := fun θ => by
    simp only [toInt, STy.subst, ATy.subst, List.length_nil, STy.subst_ext (Subst.lift_zero θ)]
  rw [e] at use₀ use₁
  obtain ⟨r, rfl, hr⟩ := shape (dom body)
  have h₀ := dom use₀
  have h₁ := dom use₁
  simp only [STy.subst] at h₀ h₁
  cases h₁ with
  | str h₁ =>
    -- the second use needs `b` in `σ`
    obtain ⟨c, hc, -⟩ := h₁.look (l := "b") (c' := .int) (by decide)
    rw [Row.look_subst v₁ fs, hr] at hc
    cases hb : r.look "b" with
    | none => rw [hb] at hc; cases hc
    | some d =>
      -- but then the first use cannot do without it
      cases h₀ with
      | str h₀ =>
        obtain ⟨c', hc', -⟩ := h₀.look (Row.look_subst_hit θ₀ hb)
        simp [Row.look, Row.access] at hc'

-- each of the two uses is fine by itself
#guard (sub [] (toInt (.str .nil)) (toInt recB)).isSome
#guard (sub [] (toInt recB) (toInt recB)).isSome

end OneML
