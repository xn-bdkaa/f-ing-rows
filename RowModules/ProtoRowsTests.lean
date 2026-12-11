import RowModules.ProtoRows

/-! Tests for the stage-2a prototype: `docs/layer2.md` §7, Examples 1–5, against the rules of
`docs/layer2-spec.md`. -/

namespace RowModules.ProtoRows.Tests
open RowModules.ProtoRows

/-! ### Tiny DSL -/

def B (s : String) : Ty := .base s
def V (s : String) : Ty := .var s
infixr:25 " ⇒ " => Ty.arr
def rec (fs : Fields) : Sig := .str fs .nil
def opn (fs : Fields) (ρ : String) : Sig := .str fs (.rvar ρ)
def val (l : String) (t : Ty) : String × Sig := (l, .val t)
def typ (l : String) (t : Ty) : String × Sig := (l, .typ t)

def loc := B "loc"
def day := B "day"
def unit := B "unit"
def int := B "int"

/-! ### Example 1: `Cached` on `WEATHER` -/

/-- The body of `WEATHER`, with its abstract types named by the given variables. -/
def weather (d w t : String) : Fields :=
  [typ "data" (V d), val "getWeatherData" (loc ⇒ day ⇒ V d),
   typ "wind" (V w), val "getWind" (loc ⇒ day ⇒ V w),
   typ "temp" (V t), val "getTemp" (loc ⇒ day ⇒ V t)]

/-- After unpacking `W :> WEATHER`, the abstract types are rigid variables of Γ. -/
def Γ₀ : Ctx := { tvars := ["δ", "ω", "θ"] }
def W : Sig := rec (weather "δ" "ω" "θ")

def cachedL : List String := ["data", "getWeatherData", "flush"]
def cachedDom : Sig := opn [typ "data" (V "d"), val "getWeatherData" (loc ⇒ day ⇒ V "d")] "ρ"
def cachedCod : Sig :=
  opn [typ "data" (V "d"), val "getWeatherData" (loc ⇒ day ⇒ V "d"), val "flush" (unit ⇒ unit)] "ρ"
def Cached : Sig := .fct ["d"] [("ρ", cachedL)] cachedDom [] cachedCod

#guard ok (Cached.wf Γ₀)

-- The body `(X − getWeatherData) + struct val getWeatherData = …; val flush = … end` has the
-- declared result signature, under `d, ρ # L, X : cachedDom`.
def Γbody : Ctx := { tvars := ["d"], rows := [("ρ", cachedL)] }
def cachedBody : Except String Sig := do
  let x ← remove cachedDom "getWeatherData"
  ext Γbody x (rec [val "getWeatherData" (loc ⇒ day ⇒ V "d"), val "flush" (unit ⇒ unit)])
#guard ok (do sub Γbody (← cachedBody) cachedCod)
-- `+` needs `ρ # {getWeatherData, flush}`; without the constraint it is rejected.
#guard err (ext {} (opn [] "ρ") (rec [val "flush" (unit ⇒ unit)])) ==
  "`ρ` is not known to lack [flush]"

-- Application: the exact remainder carries wind and temp through, with their abstract types.
def C : Except String Sig := apply Γ₀ Cached W
#guard render C ==
  "{data : [= δ], flush : [unit → unit], getTemp : [loc → day → θ], getWeatherData : [loc → day → δ], getWind : [loc → day → ω], temp : [= θ], wind : [= ω]}"
-- `C.wind` is `W.wind` (both ω): sharing survives without `where type`.
#guard render (do let c ← C; (c.lookupPath ["wind"]).getD .nil |> pure) ==
  render (do (W.lookupPath ["wind"]).getD .nil |> pure)

-- C matches WEATHER again (sealing, Example 3), with `flush` as an extra.
#guard ok (do matchSig Γ₀ (← C) ["δ'", "ω'", "θ'"] [] (rec (weather "δ'" "ω'" "θ'")))

-- Finding: `Cached` can NOT be applied to `C` directly, contrary to layer2.md Example 1:
-- the remainder now contains `flush`, which `ρ` must lack. Removing it first works.
#guard err (do apply Γ₀ Cached (← C)) == "the argument already has `flush`"
#guard render (do apply Γ₀ Cached (← remove (← C) "flush")) == render C

/-! ### Example 2: L must include codomain labels -/

def CachedBad : Sig := .fct ["d"] [("ρ", ["data", "getWeatherData"])] cachedDom [] cachedCod
#guard err (CachedBad.wf Γ₀) ==
  "`..ρ` sits next to [data, getWeatherData, flush], not covered by its lacks constraint"

def W' : Sig := rec (weather "δ" "ω" "θ" ++ [val "flush" int])
#guard err (apply Γ₀ Cached W') == "the argument already has `flush`"
#guard ok (do apply Γ₀ Cached (← remove W' "flush"))

/-! ### Example 4: contravariant ρ; application is non-monotone (O2) -/

-- F : ∀ρ. ρ # {a} ⇒ {a : [int], ..ρ} → {Use : {..ρ} → {}}
def F : Sig := .fct [] [("ρ", ["a"])] (opn [val "a" int] "ρ") []
  (rec [("Use", .fct [] [] (opn [] "ρ") [] (rec []))])
#guard ok (F.wf {})

def abc : Sig := rec [val "a" int, val "b" int, val "c" int]
def ab : Sig := rec [val "a" int, val "b" int]

#guard render (apply {} F abc) == "{Use : ∀[]. {b : [int], c : [int]} → ∃[]. {}}"
#guard render (apply {} F ab) == "{Use : ∀[]. {b : [int]} → ∃[]. {}}"
-- abc ≤ ab, but F abc ≰ F ab: the wider argument gives a less applicable `Use`.
#guard ok (sub {} abc ab)
#guard err (do sub {} (← apply {} F abc) (← apply {} F ab)) ==
  "Use: missing component `c`"
#guard ok (do sub {} (← apply {} F ab) (← apply {} F abc))

/-! ### Example 5: functor subtyping is lacks implication (M3) -/

def G₁ : Sig := .fct [] [("ρ", ["a"])] (opn [val "a" int] "ρ") [] (opn [val "a" int] "ρ")
def G₂ : Sig := .fct [] [("σ", ["a", "b"])] (opn [val "a" int, val "b" int] "σ") []
  (opn [val "a" int, val "b" int] "σ")
-- ρ # {a, c}: a stronger constraint than G₂ provides.
def G₃ : Sig := .fct [] [("ρ", ["a", "c"])] (opn [val "a" int] "ρ") [] (opn [val "a" int] "ρ")
-- ρ # {a, b}, with the named `b` of G₂ landing in the remainder: k̄ ∩ L ≠ ∅.
def G₄ : Sig := .fct [] [("ρ", ["a", "b"])] (opn [val "a" int] "ρ") [] (opn [val "a" int] "ρ")

#guard ok (G₁.wf {}) && ok (G₂.wf {}) && ok (G₃.wf {})
#guard ok (sub {} G₁ G₂)
#guard err (sub {} G₂ G₁) == "missing component `b`"
#guard err (sub {} G₃ G₂) == "`σ` is not known to lack [a, c]"
#guard err (sub {} G₄ G₂) == "the argument already has `b`"

/-! ### Subtyping with tails (§3) -/

def Γρ : Ctx := { rows := [("ρ", ["a", "b"]), ("σ", ["a"])] }
-- forget the tail
#guard ok (sub Γρ (opn [val "a" int, val "b" int] "ρ") (rec [val "a" int]))
-- same rigid tail, width on the named part
#guard ok (sub Γρ (opn [val "a" int, val "b" int] "ρ") (opn [val "a" int] "ρ"))
-- a closed record does not contain an unknown row
#guard err (sub Γρ (rec [val "a" int]) (opn [val "a" int] "ρ")) == "tail `..ρ` is not provided"
-- different rigid tails are unrelated
#guard err (sub Γρ (opn [val "a" int] "σ") (opn [val "a" int] "ρ")) == "tail `..ρ` is not provided"
-- nesting is invisible: {a, ..({b, ..ρ})} and {a, b, ..ρ} are subtypes of each other
def nested : Sig := .str [val "a" int] (.str [val "b" int] (.rvar "ρ"))
#guard ok (sub Γρ nested (opn [val "a" int, val "b" int] "ρ")) &&
  ok (sub Γρ (opn [val "a" int, val "b" int] "ρ") nested)
-- duplicate labels across nested tails are rejected by the flat view
#guard err (Sig.flat (.str [val "a" int] (.str [val "a" int] .nil))) == "duplicate label `a`"

/-! ### Inert row variables (§5.3, step 2): why `nf` must collapse them -/

-- `∀ρ. {a, ..ρ} → {b}` and `{a} → {b}` are subtypes of each other.
def Finert : Sig := .fct [] [("ρ", ["a"])] (opn [val "a" int] "ρ") [] (rec [val "b" int])
def Fclosed : Sig := .fct [] [] (rec [val "a" int]) [] (rec [val "b" int])
#guard ok (sub {} Finert Fclosed) && ok (sub {} Fclosed Finert)
-- Not inert: ρ also occurs positively in the codomain.
def Fpoly : Sig := .fct [] [("ρ", ["a"])] (opn [val "a" int] "ρ") [] (opn [] "ρ")
def Fpoly' : Sig := .fct [] [] (rec [val "a" int]) [] (rec [])
#guard ok (sub {} Fpoly Fpoly')
#guard err (sub {} Fpoly' Fpoly) == "tail `..ρ` is not provided"

/-! ### Rooting (R-row) -/

def Funrooted : Sig := .fct [] [("ρ", [])] (rec [val "a" int]) [] (opn [] "ρ")
#guard err (Funrooted.wf {}) == "row `ρ` is not rooted in the domain"

end RowModules.ProtoRows.Tests
