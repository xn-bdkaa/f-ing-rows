import RowModules.Join2b
import RowModules.Solve2

/-!
# Tests for the join with row sharing (`Join2b.lean`, spec §5.2)

The examples of `ProtoRowsAbsTests.lean` ("Joins with row sharing"), in de Bruijn form.
-/

namespace RowModules.Join2bTests

open RowModules

def rec (fs : List (Label × Sig2)) (t : Option Nat := none) : Sig2 := .str (Row2.ofFlat fs t)
def rc (fs : List (Label × Sig2)) (t : Option Nat := none) : Sig2 := .rcomp (Row2.ofFlat fs t)
def ia : Label × Sig2 := ("a", .val .int)
def ib : Label × Sig2 := ("b", .val .int)
def ix : Label × Sig2 := ("x", .val .int)
def fn (d : Sig2) : Sig2 := .fct [] d (.ex [] (rec []))


def tyS : Ty → String
  | .var i => s!"α{i}"
  | .int => "int"
  | t => s!"{repr t}"

mutual
  partial def sS : Sig2 → String
    | .val t => s!"[{tyS t}]"
    | .typ t => s!"[= {tyS t}]"
    | .sig x => s!"[= {aS x}]"
    | .str r => "{" ++ rS r ++ "}"
    | .rcomp r => "[= {" ++ rS r ++ "}]"
    | .fct ks s x => s!"∀{kS ks}. {sS s} → {aS x}"
  partial def aS : ASig2 → String
    | .ex ks s => s!"∃{kS ks}. {sS s}"
  partial def rS (r : Row2) : String :=
    ", ".intercalate ((r.fields.map fun (l, s) => s!"{l} : {sS s}") ++
      (match r.tailVar with | some j => [s!"..ρ{j}"] | none => []))
  partial def kS (ks : List Kind2) : String :=
    "[" ++ ", ".intercalate (ks.map fun k => match k with | .ty => "ty" | .row L => s!"#{L}") ++ "]"
end

def J (Γ : Ctx2) (x y : ASig2) : String :=
  match ASig2.joinB Γ x y with
  | some z => aS z
  | none => "none"

def A1 : ASig2 := .ex [.row ["a"]] (rec [("H", rec [ia] (some 0)), ("R", fn (rec [ia] (some 0)))])
def A2 : ASig2 := .ex [.row ["a"]] (rec [("H", rec [ia] (some 0)), ("G", fn (rec [ia] (some 0)))])
def A3 : ASig2 := .ex [.row ["a", "b"]]
  (rec [("H", rec [ia, ib] (some 0)), ("R", fn (rec [ia, ib] (some 0)))])
def closedH : ASig2 := .ex [] (rec [("H", rec [ia, ib])])

-- two views of one hidden row become one shared row
#guard J [] A1 A2 == "∃[#[a]]. {G : ∀[]. {a : [int], ..ρ0} → ∃[]. {}, H : {a : [int], ..ρ0}, R : ∀[]. {a : [int], ..ρ0} → ∃[]. {}}"
-- `{a, b, ..ρ₁} \/ {a, ..ρ₂}`: ρ₂ absorbs `b`
#guard J [] A3 A2 == "∃[#[a, b]]. {G : ∀[]. {a : [int], b : [int], ..ρ0} → ∃[]. {}, H : {a : [int], b : [int], ..ρ0}, R : ∀[]. {a : [int], b : [int], ..ρ0} → ∃[]. {}}"
-- a closed side is width-open: the row absorbs `b` and keeps a fresh tail
#guard J [] A1 closedH == "∃[#[a, b]]. {H : {a : [int], b : [int], ..ρ0}, R : ∀[]. {a : [int], b : [int], ..ρ0} → ∃[]. {}}"
-- a rigid tail is kept (ρ0 is Γ's κ # {a, b})
#guard J [.row ["a", "b"]] A1 (.ex [] (rec [("H", rec [ia, ib] (some 0))])) ==
  "∃[]. {H : {a : [int], b : [int], ..ρ0}, R : ∀[]. {a : [int], b : [int], ..ρ0} → ∃[]. {}}"
-- shared row components unify
#guard J [] (.ex [.row ["a"]] (rec [("r", rc [] (some 0)), ("H", rec [ia] (some 0))]))
  (.ex [] (rec [("r", rc [ix])])) == "∃[]. {H : {a : [int], x : [int]}, r : [= {x : [int]}]}"
-- a packed constraint is enforced on the solution: ρ # {b} cannot become {b}
#guard J [] (.ex [.row ["b"]] (rec [("r", rc [] (some 0))])) (.ex [] (rec [("r", rc [ib])])) == "none"
-- a rigid tail must lack what the abstract row it replaces lacks
#guard J [.row []] (.ex [.row ["c"]] (rec [("r", rc [] (some 0))]))
  (.ex [] (rec [("r", rc [] (some 0))])) == "none"
-- exact equations first, constraints follow equality (§5.2, "What a row absorbs")
#guard J [] (.ex [.row ["a"]] (rec [("H", rec [ia] (some 0)), ("r", rc [] (some 0))]))
  (.ex [.row ["a", "b"]] (rec [("H", rec [ia, ib] (some 0)), ("r", rc [] (some 0))])) ==
  "∃[#[a, b]]. {H : {a : [int], b : [int], ..ρ0}, r : [= {..ρ0}]}"
-- one hidden row shared by two records absorbs both sides' extra fields; the tail is then
-- unobservable and `nf` collapses it
#guard J [] (.ex [.row ["a"]] (rec [("A", rec [ia] (some 0)), ("B", rec [ia] (some 0))]))
  (.ex [] (rec [("A", rec [ia, ib]), ("B", rec [ia, ix])])) ==
  "∃[]. {A : {a : [int], b : [int], x : [int]}, B : {a : [int], b : [int], x : [int]}}"
-- without row binders, the 2a join (K2, `ASig2.joinB_allTy`)
#guard J [] (.ex [] (rec [ia])) (.ex [] (rec [("a", .val (.base "bool"))])) == "none"
#guard J [] (.ex [.ty] (rec [("t", .typ (.var 0)), ("x", .val (.var 0))]))
  (.ex [.ty] (rec [("t", .typ (.var 0)), ("y", .val (.var 0))])) ==
  "∃[ty]. {t : [= α0], x : [α0], y : [α0]}"

-- Absorption is a choice when the absorbing row also occurs exactly (`[= ..ρ]`): plain sharing
-- principality fails (J4 2b, `notes.md`). x = ∃ρ. {H : {a, ..ρ}, R : [= ..ρ]}, y = {H : {a, b}}.
def Xi : ASig2 := .ex [.row []] (rec [("H", rec [ia] (some 0)), ("R", rc [] (some 0))])
def Yc : ASig2 := .ex [] (rec [("H", rec [ia, ib])])
-- the join absorbs `b` into ρ
#guard J [] Xi Yc == "∃[#[a, b]]. {H : {a : [int], b : [int], ..ρ0}, R : [= {b : [int], ..ρ0}]}"
def sub (x y : ASig2) : Bool := asubA d8Solver 50 [] x y
-- w = {H : {a, b}, R : [= ∅]} is below both operands (ρ := ∅) but not below the join
def W : ASig2 := .ex [] (rec [("H", rec [ia, ib]), ("R", rc [])])
#guard sub W Xi && sub W Yc
#guard (ASig2.joinB [] Xi Yc).all fun z => !sub W z
-- z' = ∃ρ. {H : {a, b, ..ρ}, R : [= ..ρ]} (no absorption) is also a lower bound, incomparable
def Z' : ASig2 := .ex [.row ["a", "b"]] (rec [("H", rec [ia, ib] (some 0)), ("R", rc [] (some 0))])
#guard sub Z' Xi && sub Z' Yc && sub W Z'
#guard (ASig2.joinB [] Xi Yc).all fun z => !sub Z' z && !sub z Z'

end RowModules.Join2bTests
