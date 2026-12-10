import RowModules.Join
import RowModules.RowsTests

/-!
# Tests for the formal join (step 4b.1)

The join examples of `ProtoTests`, with expected strings copied from the prototype, plus an
occurs-check case. Differential test: formal join against the independent prototype.
-/

namespace RowModules.JoinTests
open RowModules RowModules.RowsTests

/-! ## E3: join as sharing -/

#guard render (SET.join ORD) ==
  "∃a b. {compare : [a → a → int], elem : [= a], insert : [a → b → b], set : [= b]}"

/-! ## E4: join clash -/

#guard render ((closed [("t", .typ .int)]).join (closed [("t", .typ (b "bool"))])) == "error"

/-! ## Join specialises (like `where type`) and is idempotent -/

#guard render (COUNTER.join (closed [("t", .typ .int)])) ==
  "{get : [int → int], incr : [int → int], t : [= int], zero : [int]}"
#guard render (COUNTER.join COUNTER) ==
  "∃a. {get : [a → int], incr : [a → a], t : [= a], zero : [a]}"
#guard render (WEATHER.join WEATHER) ==
  "∃a. {data : [= a], getTemp : [loc → day → temp], getWeatherData : [loc → day → a], getWind : [loc → day → wind]}"

/-! ## Deep join, join through a dependency, sort mismatch -/

#guard render ((ASig.ex 1 (rec [("A", rec [("t", .typ (v 0))])])).join
    (.ex 1 (rec [("A", rec [("t", .typ (v 0)), ("v", .val (v 0))])]))) ==
  "∃a. {A : {t : [= a], v : [a]}}"
#guard render ((ASig.ex 2 (rec [("t", .typ (v 0)), ("u", .typ (v 1)), ("f", .val (v 0 ⟶ v 1))])).join
    (.ex 1 (rec [("u", .typ (v 0)), ("t", .typ (v 0 ⟶ .int))]))) ==
  "∃a. {f : [(a → int) → a], t : [= a → int], u : [= a]}"
#guard render ((closed [("t", .val .int)]).join (.ex 1 (rec [("t", .typ (v 0))]))) == "error"

/-! ## Occurs check: `t = u` and `u = t → int` have no solution -/

#guard render ((ASig.ex 1 (rec [("t", .typ (v 0)), ("u", .typ (v 0))])).join
    (.ex 2 (rec [("t", .typ (v 0)), ("u", .typ (v 0 ⟶ .int))]))) == "error"

/-! ## Rigid variables are not solved: outer `?0` vs `int` clashes, `?0` vs `?0` does not -/

#guard render ((closed [("t", .typ (v 0))]).join (closed [("t", .typ .int)])) == "error"
#guard render ((closed [("t", .typ (v 0))]).join (.ex 1 (rec [("t", .typ (v 0))]))) ==
  "{t : [= ?0]}"

/-! ## `[= Ξ]` components: structural unification through binders -/

-- sharing through a nested signature solves the outer variable
#guard render ((ASig.ex 1 (rec [("M", .sig (.ex 1 (rec [("t", .typ (v 0)), ("f", .val (v 0 ⟶ v 1))])))])).join
    (.ex 0 (rec [("M", .sig (.ex 1 (rec [("f", .val (v 0 ⟶ .int)), ("t", .typ (v 0))])))]))) ==
  "{M : [= ∃a. {f : [a → int], t : [= a]}]}"
-- escape: an outer variable cannot be equated with a bound one
#guard render ((ASig.ex 1 (rec [("M", .sig (.ex 1 (rec [("t", .typ (v 0)), ("u", .typ (v 1))])))])).join
    (.ex 0 (rec [("M", .sig (.ex 1 (rec [("t", .typ (v 0)), ("u", .typ (v 0))])))]))) == "error"

/-! ## Functor components: checked for equivalence, never used to solve variables -/

-- equivalent after the sharing forced by `t`
#guard render ((ASig.ex 1 (rec [("t", .typ (v 0)), ("F", .fct 0 (rec []) (.ex 0 (rec [("y", .val (v 0))])))])).join
    (.ex 0 (rec [("t", .typ .int), ("F", .fct 0 (rec []) (.ex 0 (rec [("y", .val .int)])))]))) ==
  "{F : ∀0. {} → {y : [int]}, t : [= int]}"
-- equal functors with their own binder
#guard render ((ASig.ex 0 (rec [("F", .fct 1 (rec [("t", .typ (v 0))]) (.ex 0 (rec [("x", .val (v 0))])))])).join
    (.ex 0 (rec [("F", .fct 1 (rec [("t", .typ (v 0))]) (.ex 0 (rec [("x", .val (v 0))])))]))) ==
  "{F : ∀1. {t : [= x0]} → {x : [x0]}}"
-- the J2 counterexample: unifying through `f` would force α = β = int, which is not a glb
#guard render ((ASig.ex 1 (rec [("f", .fct 0 (rec [("x", .val (v 0))]) (.ex 0 (rec [("y", .val (v 0))])))])).join
    (.ex 1 (rec [("f", .fct 0 (rec [("x", .val .int)]) (.ex 0 (rec [("y", .val (v 0))])))]))) == "error"

end RowModules.JoinTests
