import RowModules.Official
import RowModules.TermLoop
import RowModules.ExamplesTests
import RowModules.D8ProbeTests

/-!
# The official elaborator on the test suite

Every `#guard check` / `#guard fails` of `Source2Tests.lean` and `ExamplesTests.lean`, rerun with
`elabModule`. An accepted module must also get the same signature as from `elabM2`. Pairs and a
program that only the official checker accepts are at the end.
-/

namespace RowModules.ElabDTest

def checkD (M : ModE2) : Bool :=
  match elabModule Source2Tests.C₀ M, elabM2 Source2Tests.C₀ M with
  | some (x, e), some (y, _) => Tm.infer [] e == some x.tr && decide (Sig2.sig x = Sig2.sig y)
  | _, _ => false

def failsD (M : ModE2) : Bool := (elabModule Source2Tests.C₀ M).isNone

end RowModules.ElabDTest

namespace RowModules.Source2Tests
open RowModules.ElabDTest

#guard checkD M₀
#guard checkD (.seal M₀ S₀)
#guard failsD (.seal M₀ (.decls (decls [.val "x" (.base "b")]) none))
#guard checkD F₀
#guard checkD (.struct (binds [.module "F" F₀, .module "A" (.seal M₀ S₀), .include (.app ["F"] ["A"])]))
#guard checkD idGet
#guard checkD (.struct (binds [.module "F" idGet, .module "A" wide, .module "B" (.app ["F"] ["A"]),
  .val "z" (.path ["B", "flush"])]))
#guard checkD addFlush'
#guard failsD (.fct [("ρ", ["get"])] "X" (.decls (decls [.val "get" .int]) (some "ρ"))
  (.struct (binds [.include (.path ["X"]), .val "flush" (.lit 0)])))
#guard checkD (.struct (binds [.module "F" addFlush', .module "A" (.struct (binds [.val "get" (.lit 1),
  .val "size" (.lit 2)])), .module "B" (.app ["F"] ["A"]), .val "s" (.path ["B", "size"])]))
#guard failsD (.struct (binds [.module "F" addFlush', .module "A" wide, .module "B" (.app ["F"] ["A"])]))
#guard checkD keep
#guard checkD (.struct (binds [.module "F" keep,
  .module "A" (.struct (binds [.val "a" (.lit 1), .val "c" (.lit 2)])),
  .module "R" (.app ["F"] ["A"]), .val "w" (.path ["R", "Y", "c"])]))
#guard failsD (.struct (binds [.module "F" keep, .module "A" (.struct (binds [.val "c" (.lit 2)])),
  .module "R" (.app ["F"] ["A"])]))
#guard checkD (.seal wide (.decls (decls [.val "get" .int]) none))
#guard checkD (.ext M₀ M₁)
#guard failsD (.ext M₀ M₀)
#guard checkD (.remove M₀ ["x"])
#guard checkD (.over M₀ (.struct (binds [.val "x" (.lit 4), .val "w" (.lit 5)])))
#guard checkD (.with_ (.seal M₀ S₀) (binds [.val "g" (.app (.path ["f"]) (.path ["x"]))]))
#guard checkD (.remove (.struct (binds [.module "A" M₀, .val "v" (.lit 0)])) ["A", "f"])
#guard checkD (.seal (.ext M₀ M₁) (.remove (.ext S₀ (.decls (decls [.val "z" .int]) none)) ["f"]))
#guard checkD openOps
#guard failsD (.fct [("ρ", ["a"])] "X" (.decls (decls [.val "a" .int]) (some "ρ"))
  (.remove (.path ["X"]) ["c"]))
#guard checkD (.seal M₀ (.with_ S₀ (decls [.val "x" .int])))
#guard checkD (.seal Mu S₀t)
#guard checkD (.seal M₀ S₀t)
#guard failsD (.seal (.struct (binds [.val "x" (.lit 1), .val "f" (.lam "z" (.arr .int .int) (.path ["z"]))])) S₀t)
#guard checkD (.struct (binds [.module "F" F₁, .module "A" Mu, .module "B" (.app ["F"] ["A"])]))
#guard checkD (.seal M₀ (.whereType S₀ ["t"] .int))
#guard checkD (.struct (binds [.module "S" (.seal M₀ (.whereType S₀ ["t"] .int)),
  .val "y" (.app (.path ["S", "f"]) (.lit 1))]))
#guard failsD (.struct (binds [.module "S" (.seal M₀ S₀),
  .val "y" (.app (.path ["S", "f"]) (.lit 1))]))
#guard failsD (.seal M₀ (.whereType S₀ ["t"] (.base "b")))
#guard checkD (.seal (.struct (binds [.typ "t" .int, .typ "u" .int, .val "x" (.lit 1), .val "y" (.lit 2)]))
  (.join J₁ J₂))
#guard failsD (.seal (.struct (binds [.typ "t" .int, .typ "u" .int, .val "x" (.lit 1)])) (.join J₁ J₂))
#guard failsD (.seal M₀ (.join (.decls (decls [.val "x" .int]) none)
  (.decls (decls [.val "x" (.base "b")]) none)))
#guard checkD (.fct [("ρ", ["a", "b"])] "X" (.join (.decls (decls [.val "a" .int]) (some "ρ"))
  (.decls (decls [.val "b" .int]) (some "ρ"))) (.path ["X"]))
#guard failsD (.fct [("ρ", ["a"])] "X" (.join (.decls (decls [.val "a" .int]) (some "ρ"))
  (.decls (decls [.val "b" .int]) (some "ρ"))) (.path ["X"]))
#guard checkD (.struct (binds [.row "r" internals]))
#guard checkD Impl
#guard checkD (.seal Impl SERVER)
#guard checkD (client [.module "U" (.app ["S", "Register"] ["T"])])
#guard failsD (client [.val "m" (.path ["T", "metrics"])])
#guard failsD (client [.module "V" (.ext (.path ["T"]) (.struct (binds [.val "metrics" (.lit 0)])))])
#guard failsD (client [.module "F" (.struct (binds [.val "serve" (.lam "r" .int (.path ["r"]))])),
  .module "U" (.app ["S", "Register"] ["F"])])
#guard checkD (.seal Impl (.whereRow SERVER ["internal"] internals))
#guard checkD (.struct (binds [.module "S" (.seal Impl (.whereRow SERVER ["internal"] internals)),
  .val "m" (.path ["S", "H", "metrics"])]))
#guard checkD (.seal (.struct (binds [.row "r" internals])) (.decls (decls [.rowEq "r" internals]) none))
#guard failsD (.seal (.struct (binds [.row "r" internals]))
  (.decls (decls [.rowEq "r" (.decls (decls [.val "metrics" .int]) none)]) none))
#guard checkD (.seal Impl (.join SERVER (VIEW "Register")))
#guard checkD (.remove (.remove S' ["Register"]) ["internal"])
#guard checkD (.remove (.remove (.remove S' ["Register"]) ["internal"]) ["H"])
#guard failsD (.remove (.remove S' ["internal"]) ["H"])
#guard checkD (.over (.struct (binds [.val "H" (.lit 0)])) (.remove (.remove S' ["Register"]) ["internal"]))
#guard checkD (two [])
#guard checkD (two [.module "U" (.app ["A", "Register"] ["A", "H"])])
#guard checkD (two [.module "U" (.app ["B", "Register"] ["B", "H"])])
#guard failsD (two [.module "U" (.app ["A", "Register"] ["B", "H"])])
#guard checkD (.fct [] "X" undetDom (.struct (binds [.module "H" (.path ["X", "G"])])))
#guard failsD (.struct (binds [.module "F" (.fct [] "X" undetDom
    (.struct (binds [.module "H" (.path ["X", "G"])]))),
  .module "A" polyG, .module "B" (.app ["F"] ["A"])]))
#guard checkD (.struct (binds [.module "F" (.fct [] "X" detDom
    (.struct (binds [.module "H" (.path ["X", "G"])]))),
  .module "A" (.struct (binds [.val "v" (.lit 1), .module "G" (.fct [] "Y"
    (.decls (decls [.typ "t"]) none) (.struct .nil))])),
  .module "B" (.app ["F"] ["A"])]))
#guard checkD (.struct (binds [.module "F" (.fct [] "X" undetDom (.struct .nil)),
  .module "A" polyG, .module "B" (.app ["F"] ["A"])]))
#guard checkD shadowA
#guard failsD (.struct (binds [.val "•" (.lit 1)]))

end RowModules.Source2Tests

namespace RowModules.ExamplesTests
open RowModules.ElabDTest RowModules.Source2Tests

#guard checkD Cached
#guard checkD (weatherProg [])
#guard checkD (weatherProg [.val "w" (.path ["C", "getWind"]), .val "t" (.path ["C", "getTemp"]),
  .val "f" (.path ["C", "flush"])])
#guard checkD (weatherProg [.module "T" (.seal (.struct (binds [.val "f" (.path ["C", "getWind"])]))
  (.decls (decls [.val "f" (query (.path ["W", "wind"]))]) none))])
#guard failsD (weatherProg [.module "T" (.seal (.struct (binds [.val "f" (.path ["C", "getWind"])]))
  (.decls (decls [.val "f" (query (.path ["W", "temp"]))]) none))])
#guard checkD (weatherProg [.module "C'" (.seal (.path ["C"]) (.path ["WEATHER"]))])
#guard failsD (weatherProg [.module "D" (.app ["Cached"] ["C"])])
#guard checkD (weatherProg [.module "C1" (.remove (.path ["C"]) ["flush"]),
  .module "D" (.app ["Cached"] ["C1"])])
#guard failsD (weatherProg [.module "W'" (.ext (.path ["W"])
    (.struct (binds [.val "flush" (.lit 0)]))),
  .module "D" (.app ["Cached"] ["W'"])])
#guard checkD (weatherProg [.module "W'" (.ext (.path ["W"])
    (.struct (binds [.val "flush" (.lit 0)]))),
  .module "W''" (.remove (.path ["W'"]) ["flush"]),
  .module "D" (.app ["Cached"] ["W''"])])
#guard failsD (weatherProg [.module "C'" (.seal (.path ["C"]) (.path ["WEATHER"])),
  .module "T" (.seal (.struct (binds [.val "f" (.path ["C'", "getWind"])]))
    (.decls (decls [.val "f" (query (.path ["W", "wind"]))]) none))])
#guard checkD (weatherProg [.module "C'" (.seal (.path ["C"]) (.path ["WEATHER"])),
  .module "T" (.seal (.struct (binds [.val "f" (.path ["C'", "getWind"])]))
    (.decls (decls [.val "f" (query (.path ["C'", "wind"]))]) none))])
#guard checkD (.seal G1 G1sig)
#guard checkD (.seal G2 G2sig)
#guard checkD (.seal G1 G2sig)
#guard failsD (.seal G2 G1sig)
#guard checkD AddLogging
#guard checkD (.struct (binds [.module "F" AddLogging, .module "A" app₀,
  .module "B" (.app ["F"] ["A"]),
  .val "n" (.path ["B", "name"]), .val "i" (.path ["B", "init"]), .val "l" (.path ["B", "log"]),
  .module "T" (.seal (.struct (binds [.val "z" (.path ["B", "init"])]))
    (.decls (decls [.val "z" (.path ["B", "state"])]) none))]))
#guard failsD (.struct (binds [.module "F" AddLogging,
  .module "A" (.struct (binds [.val "run" (.lam "u" unit (.path ["u"])),
    .val "log" (.lit 0)])),
  .module "B" (.app ["F"] ["A"])]))

end RowModules.ExamplesTests

/-! ## An unrooted type parameter, decided -/

namespace RowModules.ElabDTest

/-- `{x : int, f : int → int}` against `∃t. {x : t, f : t → t}`, inside functor codomains. -/
def Funr : Sig2 := .fct [] (.str .nil)
  (.ex [] (.str (.cons "x" (.val .int) (.cons "f" (.val (.arr .int .int)) .nil))))
def Gunr : Sig2 := .fct [] (.str .nil)
  (.ex [.ty] (.str (.cons "x" (.val (.var 0)) (.cons "f" (.val (.arr (.var 0) (.var 0))) .nil))))

#guard subtypeB [] Funr Gunr
#guard !subTD stdLvl (fun _ _ _ => none) [] Funr Gunr
#guard (List.range 3).all fun i => !subtypeB [] (TermLoop.N i) (TermLoop.M i)

end RowModules.ElabDTest

/-! ## Application is not restricted by levels

`Id` binds one row and is applied to a module that contains `Id` itself. -/

namespace RowModules.ExamplesTests
open RowModules.ElabDTest RowModules.Source2Tests

#guard checkD (.struct (binds [
  .module "Id" G1,
  .module "Arg" (.struct (binds [.val "a" (.lit 1), .module "F" G1])),
  .module "R" (.app ["Id"] ["Arg"])]))

end RowModules.ExamplesTests

/-! ## Levels

`IdL i = (X : {..ρ@i}) → {..ρ}`. To match `(X : {F : S}) → {F : S}` it must receive the row
`F : S`, which it may when `S` binds rows of levels below `i` only. -/

namespace RowModules.ElabDTest

/-- `∀ρ@i. {..ρ} → {..ρ}`. -/
def IdL (i : Nat) : Sig2 := .fct [.row ⟨[], i⟩] (.str (.tail (.var 0))) (.ex [] (.str (.tail (.var 0))))
/-- `∀α ρ@i. {t : [= α], ..ρ} → {..ρ}`. -/
def IdT (i : Nat) : Sig2 := .fct [.ty, .row ⟨["t"], i⟩]
  (.str (.cons "t" (.typ (.var 0)) (.tail (.var 1)))) (.ex [] (.str (.tail (.var 1))))
/-- `{F : s} → {F : s}`. -/
def Takes1 (s : Sig2) : Sig2 :=
  .fct [] (.str (.cons "F" s .nil)) (.ex [] (.str (.cons "F" s .nil)))
/-- `{t : [= int], F : s} → {F : s}`. -/
def Takes2 (s : Sig2) : Sig2 :=
  .fct [] (.str (.cons "t" (.typ .int) (.cons "F" s .nil))) (.ex [] (.str (.cons "F" s .nil)))
/-- `{} → {}`. -/
def Mono : Sig2 := .fct [] (.str .nil) (.ex [] (.str .nil))
/-- `∀ρ@0. {..ρ} → {}`: the result does not mention `ρ`. -/
def Drop1 : Sig2 := .fct [.row ⟨[], 0⟩] (.str (.tail (.var 0))) (.ex [] (.str .nil))

-- the empty row and monomorphic functors fit every level
#guard (List.range 3).all fun i => subtypeB [] (IdL i) Mono && subtypeB [] (IdL i) (Takes1 Mono)
-- a functor binding a row of level `j` fits exactly the levels above `j`
#guard (List.range 4).all fun i => (List.range 4).all fun j =>
  subtypeB [] (IdL i) (Takes1 (IdL j)) == decide (j < i)
-- a functor may stand for one of lower or equal level
#guard (List.range 4).all fun i => (List.range 4).all fun j =>
  subtypeB [] (IdL i) (IdL j) == decide (j ≤ i)
-- the number of binders plays no part
#guard !subtypeB [] (IdT 0) (Takes2 (IdL 0))
#guard subtypeB [] (IdT 1) (Takes2 (IdL 0))
-- the chain that broke transitivity when levels were binder counts: now consistent at each level
#guard (List.range 3).all fun i => (List.range 3).all fun j => (List.range 3).all fun k =>
  !(subtypeB [] (IdL i) (IdT j) && subtypeB [] (IdT j) (Takes2 (IdL k))) ||
    subtypeB [] (IdL i) (Takes2 (IdL k))
-- the row is not needed: the solver may choose a smaller one
#guard subtypeB [] Drop1 (.fct [] (.str (.cons "F" (IdL 0) .nil)) (.ex [] (.str .nil)))

end RowModules.ElabDTest

/-! ## Interpolated rows (`Interp.lean`)

Pairs that the checker with exact and D8 witnesses alone (`subTD`) misses. Without the first one the
decided relation was not transitive: `F 0 ≤ G X X` and `G X X ≤ G X U`, but not `F 0 ≤ G X U`
(`LevelLimit` in `D8ProbeTests.lean`). -/

namespace RowModules.ElabDTest

/-- Accepted, with a coercion of the right type. -/
def both (s t : Sig2) : Bool := subtypeB [] s t &&
  match Interp.coeT [] s t with
  | some e => Tm.infer [] e == some (.arr s.tr t.tr)
  | none => false
def oldB (s t : Sig2) : Bool := subTD stdLvl (complSolver stdLvl) [] s t

-- a row whose largest candidate has too high a level
#guard both (LevelLimit.F 0) (LevelLimit.G LevelLimit.X LevelLimit.X)
#guard both (LevelLimit.G LevelLimit.X LevelLimit.X) (LevelLimit.G LevelLimit.X LevelLimit.U)
#guard both (LevelLimit.F 0) (LevelLimit.G LevelLimit.X LevelLimit.U)
#guard !oldB (LevelLimit.F 0) (LevelLimit.G LevelLimit.X LevelLimit.U)
-- a glb that is not greatest
def glbS : Sig2 := .fct [.row ⟨["m"], 1⟩] (Probe.rec [] (some 0)) (.ex [] GlbLimit.C)
def glbT : Sig2 := .fct [] GlbLimit.D' (.ex [] GlbLimit.C')
#guard both glbS glbT && !oldB glbS glbT

end RowModules.ElabDTest

/-! ## Levels in source programs -/

namespace RowModules.ExamplesTests
open RowModules.ElabDTest RowModules.Source2Tests

/-- `functor [ρ@i] (X : sig ..ρ end) → X`. -/
def srcId (i : Nat) : ModE2 :=
  .fct [("ρ", { lacks := [], lv := i })] "X" (.decls .nil (some "ρ")) (.path ["X"])
/-- Its signature. -/
def srcIdS (i : Nat) : SigE2 :=
  .fct [("ρ", { lacks := [], lv := i })] "X" (.decls .nil (some "ρ")) (.decls .nil (some "ρ"))
/-- `(X : sig module F : S end) → sig module F : S end`. -/
def srcTakes (S : SigE2) : SigE2 :=
  .fct [] "X" (.decls (decls [.module "F" S]) none) (.decls (decls [.module "F" S]) none)

-- sealing checks levels, and an annotation raises them
#guard failsD (.seal (srcId 0) (srcTakes (srcIdS 0)))
#guard checkD (.seal (srcId 1) (srcTakes (srcIdS 0)))
-- the checker finds a row between two bounds: `functor (X : sig ..ρ end) → X` sealed with
-- `(X : sig val p : int, module F : S₁ end) → sig module F : S₂ end`, where `S₁ ≤ S₂`, the row may
-- not contain `p`, and `S₂` is too high for the row
def sealBetween : ModE2 :=
  let s₁ : SigE2 := .fct [] "Y" (.decls .nil none) (.decls .nil none)
  let s₂ : SigE2 := .fct [] "Y" (.decls (decls [.module "G" (srcIdS 0)]) none) (.decls .nil none)
  .seal (.fct [("ρ", { lacks := ["p"], lv := 0 })] "X" (.decls .nil (some "ρ")) (.path ["X"]))
    (.fct [] "X" (.decls (decls [.val "p" .int, .module "F" s₁]) none)
      (.decls (decls [.module "F" s₂]) none))
#guard match elabModule C₀ sealBetween with
  | some (x, e) => Tm.infer [] e == some x.tr
  | none => false
#guard (elabMD (stratAlg stdLvl (complSolver stdLvl)) C₀ sealBetween).isNone
-- application does not: `Id` applied to a module that contains `Id`, all at level 0
#guard checkD (.struct (binds [
  .module "Id" (srcId 0),
  .module "Arg" (.struct (binds [.val "a" (.lit 1), .module "F" (srcId 0)])),
  .module "R" (.app ["Id"] ["Arg"])]))

end RowModules.ExamplesTests

/-! ## Levels in the join

`A i = ∃ρ@i. {a : int, r : ⟨..ρ⟩}` and `B s = ∃ρ. {r : ⟨b : s, ..ρ⟩}` share the hidden row, so the
join pushes `b : s` into `A`'s row. That is allowed when `s` fits level `i`. -/

namespace RowModules.ElabDTest

def viewA (i : Nat) : ASig2 := .ex [.row ⟨["a"], i⟩]
  (.str (.cons "a" (.val .int) (.cons "r" (.rcomp (.tail (.var 0))) .nil)))
def viewB (s : Sig2) : ASig2 := .ex [.row ⟨["b"], 0⟩]
  (.str (.cons "r" (.rcomp (.cons "b" s (.tail (.var 0)))) .nil))

#guard ((viewA 0).joinB [] (viewB Mono)).isSome
#guard ((viewA 0).joinB [] (viewB (IdL 0))).isNone
#guard match (viewA 1).joinB [] (viewB (IdL 0)) with
  | some j => asubA genSolver 40 [] j (viewA 1) && asubA genSolver 40 [] j (viewB (IdL 0))
  | none => false

end RowModules.ElabDTest

/-! ## `module M = x` needs a module (F-ing's B-MOD: "Σ not atomic") -/

namespace RowModules.ExamplesTests
open RowModules.ElabDTest RowModules.Source2Tests

#guard failsD (.struct (binds [.val "x" (.lit 3), .module "M" (.path ["x"])]))
#guard failsD (.struct (binds [.typ "t" .int, .module "M" (.path ["t"])]))
#guard checkD (.struct (binds [.module "A" (.struct (binds [.val "x" (.lit 3)])),
  .module "M" (.path ["A"])]))

end RowModules.ExamplesTests
