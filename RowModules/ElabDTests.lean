import RowModules.Official
import RowModules.TermLoop
import RowModules.ExamplesTests

/-!
# The official elaborator on the test suite

Every `#guard check` / `#guard fails` of `Source2Tests.lean` and `ExamplesTests.lean`, rerun with
`elabModule`. An accepted module must also get the same signature as from `elabM2`.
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
#guard !subtypeB [] TermLoop.N TermLoop.M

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

/-! ## The same-binder-count limit

`IdSig = (X : {..ρ}) → {..ρ}` binds one row (level 1). To match `(X : {F : S}) → {F : S}` it must
receive the row `F : S`. If `S` is itself a functor signature binding a row, with one binder or
more, that is rejected, although the checker without levels accepts it. A monomorphic `S` is
accepted, and so is a one-binder `S` when the receiver has two binders. The limit bites only when
the row is needed: if the result does not mention `ρ`, the solver may choose a smaller row. -/

namespace RowModules.ElabDTest

/-- `∀ρ. {..ρ} → {..ρ}`, one binder. -/
def Id1 : Sig2 := .fct [.row []] (.str (.tail (.var 0))) (.ex [] (.str (.tail (.var 0))))
/-- `∀α ρ. {t : [= α], ..ρ} → {..ρ}`, two binders. -/
def Id2 : Sig2 := .fct [.ty, .row ["t"]] (.str (.cons "t" (.typ (.var 0)) (.tail (.var 1))))
  (.ex [] (.str (.tail (.var 1))))
/-- `{F : s} → {F : s}`. -/
def Takes1 (s : Sig2) : Sig2 :=
  .fct [] (.str (.cons "F" s .nil)) (.ex [] (.str (.cons "F" s .nil)))
/-- `{t : [= int], F : s} → {F : s}`. -/
def Takes2 (s : Sig2) : Sig2 :=
  .fct [] (.str (.cons "t" (.typ .int) (.cons "F" s .nil))) (.ex [] (.str (.cons "F" s .nil)))
/-- `{} → {}`. -/
def Mono : Sig2 := .fct [] (.str .nil) (.ex [] (.str .nil))
/-- `∀ρ. {..ρ} → {}`: the result does not mention `ρ`. -/
def Drop1 : Sig2 := .fct [.row []] (.str (.tail (.var 0))) (.ex [] (.str .nil))

#guard subtypeB [] Id1 (Takes1 Mono)
#guard !subtypeB [] Id1 (Takes1 Id1)
#guard !subtypeB [] Id1 (Takes1 Id2)
#guard subtypeB [] Id2 (Takes2 Id1)
#guard !subtypeB [] Id2 (Takes2 Id2)
-- without levels the rejected pairs are accepted
#guard subA genSolver 50 [] Id1 (Takes1 Id1)
#guard subA genSolver 50 [] Id1 (Takes1 Id2)
#guard subA genSolver 50 [] Id2 (Takes2 Id2)
-- **the official subtyping is not transitive**: `Id1 ≤ Id2 ≤ C` but not `Id1 ≤ C`
#guard subtypeB [] Id1 Id2
#guard subtypeB [] Id2 (Takes2 Id1)
#guard !subtypeB [] Id1 (Takes2 Id1)
#guard subA genSolver 50 [] Id1 (Takes2 Id1)
-- the row is not needed
#guard subtypeB [] Drop1 (.fct [] (.str (.cons "F" Id1 .nil)) (.ex [] (.str .nil)))

end RowModules.ElabDTest

/-! ## `module M = x` needs a module (F-ing's B-MOD: "Σ not atomic") -/

namespace RowModules.ExamplesTests
open RowModules.ElabDTest RowModules.Source2Tests

#guard failsD (.struct (binds [.val "x" (.lit 3), .module "M" (.path ["x"])]))
#guard failsD (.struct (binds [.typ "t" .int, .module "M" (.path ["t"])]))
#guard checkD (.struct (binds [.module "A" (.struct (binds [.val "x" (.lit 3)])),
  .module "M" (.path ["A"])]))

end RowModules.ExamplesTests
