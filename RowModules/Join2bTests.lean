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
    "[" ++ ", ".intercalate (ks.map fun k => match k with | .ty => "ty" | .row L => s!"#{L.lacks}" ++ (if L.lv = 0 then "" else s!"@{L.lv}")) ++ "]"
end

def J (Γ : Ctx2) (x y : ASig2) : String :=
  match ASig2.joinB Γ x y with
  | some z => aS z
  | none => "none"

def A1 : ASig2 := .ex [.row ⟨["a"], 0⟩] (rec [("H", rec [ia] (some 0)), ("R", fn (rec [ia] (some 0)))])
def A2 : ASig2 := .ex [.row ⟨["a"], 0⟩] (rec [("H", rec [ia] (some 0)), ("G", fn (rec [ia] (some 0)))])
def A3 : ASig2 := .ex [.row ⟨["a", "b"], 0⟩]
  (rec [("H", rec [ia, ib] (some 0)), ("R", fn (rec [ia, ib] (some 0)))])
def closedH : ASig2 := .ex [] (rec [("H", rec [ia, ib])])

-- two views of one hidden row become one shared row
#guard J [] A1 A2 == "∃[#[a]]. {G : ∀[]. {a : [int], ..ρ0} → ∃[]. {}, H : {a : [int], ..ρ0}, R : ∀[]. {a : [int], ..ρ0} → ∃[]. {}}"
-- `{a, b, ..ρ₁} \/ {a, ..ρ₂}`: ρ₂ absorbs `b`
#guard J [] A3 A2 == "∃[#[a, b]]. {G : ∀[]. {a : [int], b : [int], ..ρ0} → ∃[]. {}, H : {a : [int], b : [int], ..ρ0}, R : ∀[]. {a : [int], b : [int], ..ρ0} → ∃[]. {}}"
-- a closed side is width-open: the row absorbs `b` and keeps a fresh tail
#guard J [] A1 closedH == "∃[#[a, b]]. {H : {a : [int], b : [int], ..ρ0}, R : ∀[]. {a : [int], b : [int], ..ρ0} → ∃[]. {}}"
-- a rigid tail is kept (ρ0 is Γ's κ # {a, b})
#guard J [.row ⟨["a", "b"], 0⟩] A1 (.ex [] (rec [("H", rec [ia, ib] (some 0))])) ==
  "∃[]. {H : {a : [int], b : [int], ..ρ0}, R : ∀[]. {a : [int], b : [int], ..ρ0} → ∃[]. {}}"
-- shared row components unify
#guard J [] (.ex [.row ⟨["a"], 0⟩] (rec [("r", rc [] (some 0)), ("H", rec [ia] (some 0))]))
  (.ex [] (rec [("r", rc [ix])])) == "∃[]. {H : {a : [int], x : [int]}, r : [= {x : [int]}]}"
-- a packed constraint is enforced on the solution: ρ # {b} cannot become {b}
#guard J [] (.ex [.row ⟨["b"], 0⟩] (rec [("r", rc [] (some 0))])) (.ex [] (rec [("r", rc [ib])])) == "none"
-- a rigid tail must lack what the abstract row it replaces lacks
#guard J [.row ⟨[], 0⟩] (.ex [.row ⟨["c"], 0⟩] (rec [("r", rc [] (some 0))]))
  (.ex [] (rec [("r", rc [] (some 0))])) == "none"
-- sharing is exact (2026-12-12): the views disagree (`H = {a, ..r}` and `H = {a, b, ..r}` for
-- the same row `r`), so ρ ≐ (b ; ρ) has no solution. (The prototype's 2026-12-11 refinement,
-- which left `b` next to the row, gave `{H : {a, b, ..ρ}, r : [= ..ρ]}`; it made the join
-- depend on field order, see below.)
#guard J [] (.ex [.row ⟨["a"], 0⟩] (rec [("H", rec [ia] (some 0)), ("r", rc [] (some 0))]))
  (.ex [.row ⟨["a", "b"], 0⟩] (rec [("H", rec [ia, ib] (some 0)), ("r", rc [] (some 0))])) == "none"
-- one hidden row shared by two records absorbs both sides' extra fields; the tail is then
-- unobservable and `nf` collapses it
#guard J [] (.ex [.row ⟨["a"], 0⟩] (rec [("A", rec [ia] (some 0)), ("B", rec [ia] (some 0))]))
  (.ex [] (rec [("A", rec [ia, ib]), ("B", rec [ia, ix])])) ==
  "∃[]. {A : {a : [int], b : [int], x : [int]}, B : {a : [int], b : [int], x : [int]}}"
-- without row binders, the 2a join (K2, `ASig2.joinB_allTy`)
#guard J [] (.ex [] (rec [ia])) (.ex [] (rec [("a", .val (.base "bool"))])) == "none"
#guard J [] (.ex [.ty] (rec [("t", .typ (.var 0)), ("x", .val (.var 0))]))
  (.ex [.ty] (rec [("t", .typ (.var 0)), ("y", .val (.var 0))])) ==
  "∃[ty]. {t : [= α0], x : [α0], y : [α0]}"

-- Absorption is a choice when the absorbing row also occurs exactly (`[= ..ρ]`): plain sharing
-- principality fails (J4 2b, `notes.md`). x = ∃ρ. {H : {a, ..ρ}, R : [= ..ρ]}, y = {H : {a, b}}.
def Xi : ASig2 := .ex [.row ⟨[], 0⟩] (rec [("H", rec [ia] (some 0)), ("R", rc [] (some 0))])
def Yc : ASig2 := .ex [] (rec [("H", rec [ia, ib])])
-- the join absorbs `b` into ρ
#guard J [] Xi Yc == "∃[#[a, b]]. {H : {a : [int], b : [int], ..ρ0}, R : [= {b : [int], ..ρ0}]}"
def sub (x y : ASig2) : Bool := asubA d8Solver 50 [] x y
-- w = {H : {a, b}, R : [= ∅]} is below both operands (ρ := ∅) but not below the join
def W : ASig2 := .ex [] (rec [("H", rec [ia, ib]), ("R", rc [])])
#guard sub W Xi && sub W Yc
#guard (ASig2.joinB [] Xi Yc).all fun z => !sub W z
-- z' = ∃ρ. {H : {a, b, ..ρ}, R : [= ..ρ]} (no absorption) is also a lower bound, incomparable
def Z' : ASig2 := .ex [.row ⟨["a", "b"], 0⟩] (rec [("H", rec [ia, ib] (some 0)), ("R", rc [] (some 0))])
#guard sub Z' Xi && sub Z' Yc && sub W Z'
#guard (ASig2.joinB [] Xi Yc).all fun z => !sub Z' z && !sub z Z'

-- The join does not depend on field order. With the 2026-12-11 refinement (excluded labels
-- stay next to the row), x ∨ y was undefined and x' ∨ y' (fields B before A) was not.
def Xo : ASig2 := .ex [.row ⟨[], 0⟩] (rec [("A", rec [] (some 0)), ("B", rec [] (some 0))])
def il : Label × Sig2 := ("l", .val .int)
def Yo : ASig2 := .ex [.row ⟨[], 0⟩, .row ⟨["l"], 0⟩] (rec [("A", rec [il] (some 0)), ("B", rec [] (some 1))])
def Xo' : ASig2 := .ex [.row ⟨[], 0⟩] (rec [("B", rec [] (some 0)), ("A", rec [] (some 0))])
def Yo' : ASig2 := .ex [.row ⟨[], 0⟩, .row ⟨["l"], 0⟩] (rec [("B", rec [] (some 1)), ("A", rec [il] (some 0))])
-- both undefined: the shared row would have to hold `l` (A) and lack it (B, through σ # {l})
#guard J [] Xo Yo == "none" && J [] Xo' Yo' == "none" && J [] Yo Xo == "none"
-- {A : {l}, B : {}} is still a lower bound, but not a sharing one (ρ := ∅ does not unify the
-- views of A)
#guard sub (.ex [] (rec [("A", rec [il]), ("B", rec [])])) Xo &&
  sub (.ex [] (rec [("A", rec [il]), ("B", rec [])])) Yo

-- Definedness has the stage 2a exception (decided 2026-12-16): shared functor and `[= Ξ]`
-- components emit only a check, no row equations, so rows linked only through them stay apart
-- in the solution. x = ∃ρ₁.{H : {..ρ₁}, F : {..ρ₁} → {}}, y = ∃ρ₂.{G : {..ρ₂}, F : {..ρ₂} → {}}:
-- w = ∃ρ.{H, G : {..ρ}, F : {..ρ} → {}} is a sharing lower bound (ρ₁ = ρ₂ = ρ), the join is undefined.
def Xf : ASig2 := .ex [.row ⟨[], 0⟩] (rec [("H", rec [] (some 0)), ("F", fn (rec [] (some 0)))])
def Yf : ASig2 := .ex [.row ⟨[], 0⟩] (rec [("G", rec [] (some 0)), ("F", fn (rec [] (some 0)))])
def Wf : ASig2 := .ex [.row ⟨[], 0⟩]
  (rec [("H", rec [] (some 0)), ("G", rec [] (some 0)), ("F", fn (rec [] (some 0)))])
#guard J [] Xf Yf == "none" && sub Wf Xf && sub Wf Yf
-- the same through `[= Ξ]`
def Xs : ASig2 := .ex [.row ⟨[], 0⟩] (rec [("H", rec [] (some 0)), ("T", .sig (.ex [] (rec [] (some 0))))])
def Ys : ASig2 := .ex [.row ⟨[], 0⟩] (rec [("G", rec [] (some 0)), ("T", .sig (.ex [] (rec [] (some 0))))])
def Ws : ASig2 := .ex [.row ⟨[], 0⟩]
  (rec [("H", rec [] (some 0)), ("G", rec [] (some 0)), ("T", .sig (.ex [] (rec [] (some 0))))])
#guard J [] Xs Ys == "none" && sub Ws Xs && sub Ws Ys
-- a shared record linking the rows makes the join defined
#guard J [] (.ex [.row ⟨[], 0⟩] (rec [("H", rec [] (some 0)), ("K", rec [] (some 0)), ("F", fn (rec [] (some 0)))]))
  (.ex [.row ⟨[], 0⟩] (rec [("G", rec [] (some 0)), ("K", rec [] (some 0)), ("F", fn (rec [] (some 0)))])) ==
  "∃[#[]]. {F : ∀[]. {..ρ0} → ∃[]. {}, G : {..ρ0}, H : {..ρ0}, K : {..ρ0}}"

-- Tail obligations compare components by normal form (2026-12-16). Syntactic comparison made
-- the join depend on field order inside components: ρ's two views {l : {a, b}} and
-- {l : {b, a}} share, but `oblB` rejected the second.
def Xl : ASig2 := .ex [.row ⟨[], 0⟩] (rec [("A", rec [] (some 0)), ("B", rec [] (some 0))])
def Yl : ASig2 := .ex [] (rec [("A", rec [("l", rec [ia, ib])]), ("B", rec [("l", rec [ib, ia])])])
def Yl' : ASig2 := .ex [] (rec [("A", rec [("l", rec [ia, ib])]), ("B", rec [("l", rec [ia, ib])])])
#guard J [] Xl Yl == J [] Xl Yl' && J [] Xl Yl ==
  "∃[]. {A : {l : {a : [int], b : [int]}}, B : {l : {a : [int], b : [int]}}}"

-- The exception also covers functor components that the row solver pairs inside shared rows
-- (decided 2026-12-16): the solver returns its non-row component pairs and the join checks them
-- by normal form. Here ρ's two views pair `F : {..ρ₀} → {}` with `F : {..ρ₁} → {}`.
def Xn : ASig2 := .ex [.row ⟨[], 0⟩] (rec [("A", rec [] (some 0)), ("B", rec [] (some 0))])
def Yn : ASig2 := .ex [.row ⟨[], 0⟩, .row ⟨[], 0⟩]
  (rec [("A", rec [("F", fn (rec [] (some 0)))]), ("B", rec [("F", fn (rec [] (some 1)))]),
        ("H", rec [] (some 0)), ("G", rec [] (some 1))])
def Wn : ASig2 := .ex [.row ⟨[], 0⟩]
  (rec [("A", rec [("F", fn (rec [] (some 0)))]), ("B", rec [("F", fn (rec [] (some 0)))]),
        ("H", rec [] (some 0)), ("G", rec [] (some 0))])
#guard J [] Xn Yn == "none" && sub Wn Xn && sub Wn Yn

end RowModules.Join2bTests
