import RowModules.ProtoRows

/-!
# Branch coverage of the stage-2a prototype (`docs/prototype-plan.md`, P1)

Every branch of `ProtoRows.lean` has at least one test below, tagged with its ID. A branch is a
pattern-match arm, an `if`/`unless`, or a `throw`. When code is added, its branches are added
to this inventory in the same commit.

## Inventory

* `Sig.flat`: `[flat.nil] [flat.rvar] [flat.str] [flat.nested] [flat.dup.same]
  [flat.dup.nested] [flat.notrec]`
* `Ty.toStr` / `Sig.toStr`: `[ty.var] [ty.base] [ty.arr] [ty.arr.left] [str.val] [str.typ]
  [str.fct] [str.closed] [str.open] [str.sorted] [str.error]`
* `Ty.subst`: `[tsub.hit] [tsub.miss] [tsub.base] [tsub.arr]`
* `Sig.subst`: `[sub.val] [sub.typ] [sub.str] [sub.nil] [sub.rvar.hit] [sub.rvar.miss]
  [sub.fct.as] [sub.fct.bs] [sub.fct.rs] [sub.fct.free]`
* `Ctx.lacks`: `[lacks.empty] [lacks.none] [lacks.one] [lacks.union] [lacks.short]`
* `rowLacks`: `[rl.notrec] [rl.label] [rl.tail.ok] [rl.tail.no] [rl.closed]`
* `Sig.lookupPath`: `[lp.nil] [lp.hit] [lp.deep] [lp.miss] [lp.notrec] [lp.nested]`
* `Sig.firstRoot`: `[root.top] [root.deep] [root.order] [root.none] [root.notrec] [root.nofct]
  [root.nested]`
* `Sig.typeRoot`: `[troot.direct] [troot.deep] [troot.other] [troot.manifest] [troot.order]
  [troot.val] [troot.nofct]`
* `Sig.wf`: `[wf.val] [wf.typ] [wf.rec] [wf.dup] [wf.field] [wf.tail.ok] [wf.tail.no]
  [wf.fct.ok] [wf.fct.dom] [wf.fct.cod] [wf.fct.unrooted] [wf.fct.nofct] [wf.bare]`
* `matchSig`:
  * rows: `[m.row.unrooted] [m.row.nopath] [m.row.notrec] [m.row.top.notrec] [m.row.missing]
    [m.row.rem.closed] [m.row.rem.open] [m.row.deep] [m.row.two] [m.row.second.ok]
    [m.row.second.no]`
  * types: `[m.ty.unrooted] [m.ty.nocomp] [m.ty.val] [m.ty.ok]`
  * lacks: `[m.lacks.label] [m.lacks.tail] [m.lacks.first]`
  * check: `[m.check]`
* `sub`:
  * components: `[s.val.eq] [s.val.ne] [s.typ.eq] [s.typ.ne]`
  * records: `[s.rec.width] [s.rec.missing] [s.rec.deep] [s.rec.tail.none] [s.rec.tail.same]
    [s.rec.tail.no] [s.rec.tail.other]`
  * functors: `[s.fct.ok] [s.fct.dom] [s.fct.cod] [s.fct.poly] [s.fct.gen.in] [s.fct.gen.both]
    [s.fct.gen.no]`
  * other: `[s.sort.comp] [s.sort.rec]`
* `apply`: `[app.ok] [app.gen] [app.notfct] [app.fail]`
* `remove`: `[rm.closed] [rm.open] [rm.nested] [rm.missing] [rm.intail] [rm.notrec]`
* `ext`: `[ext.both] [ext.two] [ext.left.ok] [ext.left.no] [ext.right.ok] [ext.right.no]
  [ext.closed] [ext.nested]`

## Findings (P1)

* `Sig.wf` silently accepted a bare row (`.nil`, `.rvar ρ`) in signature position, also as a
  field. It is now rejected: `[wf.bare]`.
* `sub` reported a sort mismatch (`[int]` vs `[= int]`, record vs functor) as "not a
  structure". It now says "sort mismatch": `[s.sort.comp]`, `[s.sort.rec]`.
* `matchSig` reported a non-record at a row root as "not a structure" without a path. It now
  names the component: `[m.row.notrec]`, `[m.row.top.notrec]`.
* Spec observation, `[m.lacks.first]`: when both the lacks check and the subtyping check would
  fail, the lacks error is reported, following the spec's step order (§4). This is intended:
  lacks errors are the more specific diagnosis (`layer2.md` Example 2).
-/

namespace RowModules.ProtoRows.Coverage
open RowModules.ProtoRows

def B (s : String) : Ty := .base s
def V (s : String) : Ty := .var s
infixr:25 " ⇒ " => Ty.arr
def rec (fs : Fields) : Sig := .str fs .nil
def opn (fs : Fields) (ρ : String) : Sig := .str fs (.rvar ρ)
def val (l : String) (t : Ty) : String × Sig := (l, .val t)
def typ (l : String) (t : Ty) : String × Sig := (l, .typ t)
def int := B "int"
def bool := B "bool"
def ia := val "a" int
def ib := val "b" int
def ic := val "c" int

def flatStr (s : Sig) : String :=
  match s.flat with
  | .ok (fs, t) => s!"{fs.map (·.1)} {t}"
  | .error e => s!"error: {e}"

def showM (r : Except String (List (String × Ty) × List (String × Sig))) : String :=
  match r with
  | .ok (θ, φ) => s!"{θ.map fun (a, t) => s!"{a}:={t.toStr}"} {φ.map fun (ρ, r) => s!"{ρ}:={r.toStr}"}"
  | .error e => s!"error: {e}"

def pathOf (o : Option Sig) : String := (o.map Sig.toStr).getD "none"

/-! ### `Sig.flat` -/

#guard flatStr .nil == "[] none"                                             -- [flat.nil]
#guard flatStr (.rvar "ρ") == "[] (some ρ)"                                  -- [flat.rvar]
#guard flatStr (opn [ia, ib] "ρ") == "[a, b] (some ρ)"                       -- [flat.str]
#guard flatStr (.str [ia] (.str [ib] (.str [] (.rvar "ρ")))) == "[a, b] (some ρ)"  -- [flat.nested]
#guard flatStr (rec [ia, ia]) == "error: duplicate label `a`"                -- [flat.dup.same]
#guard flatStr (.str [ia] (.str [ia] .nil)) == "error: duplicate label `a`"  -- [flat.dup.nested]
#guard flatStr (.val int) == "error: not a structure"                        -- [flat.notrec]

/-! ### Printing -/

#guard (V "a").toStr == "a"                                                  -- [ty.var]
#guard int.toStr == "int"                                                    -- [ty.base]
#guard (int ⇒ int ⇒ int).toStr == "int → int → int"                         -- [ty.arr]
#guard ((int ⇒ int) ⇒ int).toStr == "(int → int) → int"                     -- [ty.arr.left]
#guard (Sig.val int).toStr == "[int]"                                        -- [str.val]
#guard (Sig.typ int).toStr == "[= int]"                                      -- [str.typ]
#guard (Sig.fct ["d"] [("ρ", ["a"])] (opn [ia] "ρ") [] (rec [])).toStr ==
  "∀[d, ρ#[a]]. {a : [int], ..ρ} → ∃[]. {}"                                  -- [str.fct]
#guard (rec [ia]).toStr == "{a : [int]}"                                     -- [str.closed]
#guard (opn [ia] "ρ").toStr == "{a : [int], ..ρ}"                            -- [str.open]
#guard (rec [ib, ia]).toStr == "{a : [int], b : [int]}"                      -- [str.sorted]
#guard (rec [ia, ia]).toStr == "<duplicate label `a`>"                       -- [str.error]

/-! ### Substitution -/

#guard (V "a").subst [("a", int)] == int                                     -- [tsub.hit]
#guard (V "a").subst [("b", int)] == V "a"                                   -- [tsub.miss]
#guard int.subst [("a", bool)] == int                                        -- [tsub.base]
#guard (V "a" ⇒ V "b").subst [("a", int)] == (int ⇒ V "b")                  -- [tsub.arr]

#guard ((Sig.val (V "a")).subst [("a", int)] []).toStr == "[int]"            -- [sub.val]
#guard ((Sig.typ (V "a")).subst [("a", int)] []).toStr == "[= int]"          -- [sub.typ]
#guard ((rec [val "x" (V "a")]).subst [("a", int)] []).toStr == "{x : [int]}"  -- [sub.str]
#guard (match Sig.nil.subst [] [("ρ", rec [ia])] with | .nil => true | _ => false)  -- [sub.nil]
-- `..ρ` becomes the nested tail `..(r)`, not a flattened record.
#guard (match (opn [ia] "ρ").subst [] [("ρ", rec [ib])] with
  | .str [_] (.str [] (.str [_] .nil)) => true | _ => false)                 -- [sub.rvar.hit]
#guard ((opn [ia] "ρ").subst [] [("ρ", rec [ib])]).toStr == "{a : [int], b : [int]}"
#guard ((opn [ia] "σ").subst [] [("ρ", rec [ib])]).toStr == "{a : [int], ..σ}"  -- [sub.rvar.miss]
-- Bound variables shadow the substitution.
def fAs : Sig := .fct ["a"] [] (rec [typ "t" (V "a")]) [] (rec [val "x" (V "a")])
#guard (fAs.subst [("a", int)] []).toStr == fAs.toStr                       -- [sub.fct.as]
def fBs : Sig := .fct [] [] (rec [val "y" (V "b")]) ["b"] (rec [typ "t" (V "b")])
#guard (fBs.subst [("b", int)] []).toStr == "∀[]. {y : [int]} → ∃[b]. {t : [= b]}"  -- [sub.fct.bs]
def fRs : Sig := .fct [] [("ρ", [])] (opn [] "ρ") [] (opn [] "ρ")
#guard (fRs.subst [] [("ρ", rec [ia])]).toStr == fRs.toStr                  -- [sub.fct.rs]
#guard ((Sig.fct [] [] (opn [] "σ") [] (rec [])).subst [] [("σ", rec [ib])]).toStr ==
  "∀[]. {b : [int]} → ∃[]. {}"                                               -- [sub.fct.free]

/-! ### Lacks -/

def Γl : Ctx := { rows := [("ρ", ["a"]), ("ρ", ["b"]), ("σ", ["a"])] }
#guard Γl.lacks "τ" [] == true                                               -- [lacks.empty]
#guard Γl.lacks "τ" ["a"] == false                                           -- [lacks.none]
#guard Γl.lacks "σ" ["a"] == true                                            -- [lacks.one]
#guard Γl.lacks "ρ" ["a", "b"] == true                                       -- [lacks.union]
#guard Γl.lacks "σ" ["a", "b"] == false                                      -- [lacks.short]

#guard err (rowLacks Γl (.val int) []) == "not a structure"                  -- [rl.notrec]
#guard err (rowLacks Γl (rec [ia]) ["a"]) == "the argument already has `a`"  -- [rl.label]
#guard ok (rowLacks Γl (opn [ic] "ρ") ["a", "b"])                            -- [rl.tail.ok]
#guard err (rowLacks Γl (opn [] "σ") ["b"]) == "`σ` is not known to lack [b]"  -- [rl.tail.no]
#guard ok (rowLacks Γl (rec [ic]) ["a", "b"])                                -- [rl.closed]

/-! ### Paths and roots -/

def sP : Sig := rec [("A", rec [val "x" int]), val "y" int]
#guard pathOf (sP.lookupPath []) == sP.toStr                                 -- [lp.nil]
#guard pathOf (sP.lookupPath ["y"]) == "[int]"                               -- [lp.hit]
#guard pathOf (sP.lookupPath ["A", "x"]) == "[int]"                          -- [lp.deep]
#guard pathOf (sP.lookupPath ["z"]) == "none"                                -- [lp.miss]
#guard pathOf (sP.lookupPath ["y", "q"]) == "none"                           -- [lp.notrec]
#guard pathOf ((Sig.str [] (.str [val "x" int] .nil)).lookupPath ["x"]) == "[int]"  -- [lp.nested]

#guard (opn [ia] "ρ").firstRoot "ρ" == some []                               -- [root.top]
#guard (rec [("A", opn [] "ρ")]).firstRoot "ρ" == some ["A"]                 -- [root.deep]
-- pre-order, labels sorted: A (and its subtree) before B
#guard (rec [("B", opn [] "ρ"), ("A", rec [("C", opn [] "ρ")])]).firstRoot "ρ" ==
  some ["A", "C"]                                                            -- [root.order]
#guard (rec [ia]).firstRoot "ρ" == none                                      -- [root.none]
#guard (Sig.val int).firstRoot "ρ" == none                                   -- [root.notrec]
#guard (rec [("F", .fct [] [] (opn [] "ρ") [] (rec []))]).firstRoot "ρ" == none  -- [root.nofct]
#guard (Sig.str [] (.str [] (.rvar "ρ"))).firstRoot "ρ" == some []           -- [root.nested]

#guard (Sig.typ (V "a")).typeRoot "a" == some []                             -- [troot.direct]
#guard (rec [("A", rec [typ "t" (V "a")])]).typeRoot "a" == some ["A", "t"]  -- [troot.deep]
#guard (rec [typ "t" (V "b")]).typeRoot "a" == none                          -- [troot.other]
#guard (rec [typ "t" int]).typeRoot "a" == none                              -- [troot.manifest]
#guard (rec [typ "u" (V "a"), typ "t" (V "a")]).typeRoot "a" == some ["t"]   -- [troot.order]
#guard (rec [val "x" (V "a")]).typeRoot "a" == none                          -- [troot.val]
#guard (rec [("F", .fct [] [] (rec [typ "t" (V "a")]) [] (rec []))]).typeRoot "a" == none  -- [troot.nofct]

/-! ### Well-formedness -/

def Γw : Ctx := { rows := [("ρ", ["a"])] }
#guard ok ((Sig.val int).wf {})                                              -- [wf.val]
#guard ok ((Sig.typ int).wf {})                                              -- [wf.typ]
#guard ok ((rec [ia, ("A", rec [ib])]).wf {})                                -- [wf.rec]
#guard err ((rec [ia, ia]).wf {}) == "duplicate label `a`"                   -- [wf.dup]
#guard err ((rec [("A", opn [ib] "ρ")]).wf Γw) ==
  "`..ρ` sits next to [b], not covered by its lacks constraint"              -- [wf.field]
#guard ok ((opn [ia] "ρ").wf Γw)                                             -- [wf.tail.ok]
#guard err ((opn [ia, ib] "ρ").wf Γw) ==
  "`..ρ` sits next to [a, b], not covered by its lacks constraint"           -- [wf.tail.no]
#guard ok ((Sig.fct [] [("ρ", ["a"])] (opn [ia] "ρ") [] (opn [ia] "ρ")).wf {})  -- [wf.fct.ok]
#guard err ((Sig.fct [] [("ρ", [])] (opn [ia] "ρ") [] (rec [])).wf {}) ==
  "`..ρ` sits next to [a], not covered by its lacks constraint"              -- [wf.fct.dom]
#guard err ((Sig.fct [] [("ρ", ["a"])] (opn [ia] "ρ") [] (opn [ib] "ρ")).wf {}) ==
  "`..ρ` sits next to [b], not covered by its lacks constraint"              -- [wf.fct.cod]
#guard err ((Sig.fct [] [("ρ", [])] (rec [ia]) [] (opn [] "ρ")).wf {}) ==
  "row `ρ` is not rooted in the domain"                                      -- [wf.fct.unrooted]
-- a tail inside a functor component of the domain is not a root
#guard err ((Sig.fct [] [("ρ", [])] (rec [("F", .fct [] [] (opn [] "ρ") [] (rec []))]) []
  (rec [])).wf {}) == "row `ρ` is not rooted in the domain"                  -- [wf.fct.nofct]
#guard err (Sig.nil.wf {}) == "a bare row is not a signature"                -- [wf.bare]
#guard err ((rec [("x", .rvar "ρ")]).wf Γw) == "a bare row is not a signature"

/-! ### Matching -/

#guard showM (matchSig {} (rec []) [] [("ρ", [])] (rec [ia])) ==
  "error: row `ρ` is not rooted"                                             -- [m.row.unrooted]
#guard showM (matchSig {} (rec []) [] [("ρ", [])] (rec [("A", opn [] "ρ")])) ==
  "error: no component `A`"                                                  -- [m.row.nopath]
#guard showM (matchSig {} (rec [val "A" int]) [] [("ρ", [])] (rec [("A", opn [] "ρ")])) ==
  "error: `A` is not a structure"                                            -- [m.row.notrec]
#guard showM (matchSig {} (.val int) [] [("ρ", [])] (opn [] "ρ")) ==
  "error: the argument is not a structure"                                   -- [m.row.top.notrec]
#guard showM (matchSig {} (rec [ib]) [] [("ρ", ["a"])] (opn [ia] "ρ")) ==
  "error: missing component `a`"                                             -- [m.row.missing]
#guard showM (matchSig {} (rec [ia, ib]) [] [("ρ", ["a"])] (opn [ia] "ρ")) ==
  "[] [ρ:={b : [int]}]"                                                      -- [m.row.rem.closed]
#guard showM (matchSig { rows := [("σ", ["a", "b"])] } (opn [ia, ib] "σ") [] [("ρ", ["a"])]
  (opn [ia] "ρ")) == "[] [ρ:={b : [int], ..σ}]"                              -- [m.row.rem.open]
#guard showM (matchSig {} (rec [("A", rec [val "x" int])]) [] [("ρ", [])]
  (rec [("A", opn [] "ρ")])) == "[] [ρ:={x : [int]}]"                        -- [m.row.deep]
#guard showM (matchSig {} (rec [("A", rec [val "x" int]), ("B", rec [val "y" int])]) []
  [("ρ", []), ("σ", [])] (rec [("A", opn [] "ρ"), ("B", opn [] "σ")])) ==
  "[] [ρ:={x : [int]}, σ:={y : [int]}]"                                      -- [m.row.two]
-- A second occurrence of ρ is checked, not solved: width is allowed there.
def twice : Sig := rec [("A", opn [] "ρ"), ("B", opn [] "ρ")]
#guard showM (matchSig {} (rec [("A", rec [val "x" int]), ("B", rec [val "x" int, val "y" int])])
  [] [("ρ", [])] twice) == "[] [ρ:={x : [int]}]"                             -- [m.row.second.ok]
#guard showM (matchSig {} (rec [("A", rec [val "x" int]), ("B", rec [val "y" int])])
  [] [("ρ", [])] twice) == "error: B: missing component `x`"                 -- [m.row.second.no]

#guard showM (matchSig {} (rec []) ["a"] [] (rec [val "x" (V "a")])) ==
  "error: type `a` is unrooted (unsupported in the prototype)"               -- [m.ty.unrooted]
#guard showM (matchSig {} (rec []) ["a"] [] (rec [typ "t" (V "a")])) ==
  "error: no type component `t`"                                             -- [m.ty.nocomp]
#guard showM (matchSig {} (rec [val "t" int]) ["a"] [] (rec [typ "t" (V "a")])) ==
  "error: no type component `t`"                                             -- [m.ty.val]
#guard showM (matchSig {} (rec [typ "t" int]) ["a"] [] (rec [typ "t" (V "a")])) ==
  "[a:=int] []"                                                              -- [m.ty.ok]

#guard showM (matchSig {} (rec [ia, ib]) [] [("ρ", ["a", "b"])] (opn [ia] "ρ")) ==
  "error: the argument already has `b`"                                      -- [m.lacks.label]
#guard showM (matchSig { rows := [("σ", ["a"])] } (opn [ia] "σ") [] [("ρ", ["a", "b"])]
  (opn [ia] "ρ")) == "error: `σ` is not known to lack [a, b]"                -- [m.lacks.tail]
-- lacks and check would both fail (b clashes; a has the wrong type): lacks is reported
#guard showM (matchSig {} (rec [val "a" bool, ib]) [] [("ρ", ["a", "b"])] (opn [ia] "ρ")) ==
  "error: the argument already has `b`"                                      -- [m.lacks.first]
#guard showM (matchSig {} (rec [typ "t" int, val "x" bool]) ["a"] []
  (rec [typ "t" (V "a"), val "x" (V "a")])) ==
  "error: x: value types differ: bool vs int"                                -- [m.check]

/-! ### Subtyping -/

#guard ok (sub {} (.val int) (.val int))                                     -- [s.val.eq]
#guard err (sub {} (.val int) (.val bool)) == "value types differ: int vs bool"  -- [s.val.ne]
#guard ok (sub {} (.typ int) (.typ int))                                     -- [s.typ.eq]
#guard err (sub {} (.typ int) (.typ bool)) == "types differ: int vs bool"    -- [s.typ.ne]
#guard ok (sub {} (rec [ia, ib]) (rec [ia]))                                 -- [s.rec.width]
#guard err (sub {} (rec [ia]) (rec [ia, ib])) == "missing component `b`"     -- [s.rec.missing]
#guard err (sub {} (rec [("A", rec [val "x" int])]) (rec [("A", rec [val "x" bool])])) ==
  "A: x: value types differ: int vs bool"                                    -- [s.rec.deep]
def Γs : Ctx := { rows := [("ρ", ["a", "b"]), ("σ", ["a", "b"])] }
#guard ok (sub Γs (opn [ia] "ρ") (rec [ia]))                                 -- [s.rec.tail.none]
#guard ok (sub Γs (opn [ia, ib] "ρ") (opn [ia] "ρ"))                         -- [s.rec.tail.same]
#guard err (sub Γs (rec [ia]) (opn [ia] "ρ")) == "tail `..ρ` is not provided"  -- [s.rec.tail.no]
#guard err (sub Γs (opn [ia] "σ") (opn [ia] "ρ")) == "tail `..ρ` is not provided"  -- [s.rec.tail.other]

def fn (d c : Sig) : Sig := .fct [] [] d [] c
#guard ok (sub {} (fn (rec [ia]) (rec [ia, ib])) (fn (rec [ia, ib]) (rec [ia])))  -- [s.fct.ok]
#guard err (sub {} (fn (rec [ia, ib]) (rec [])) (fn (rec [ia]) (rec []))) ==
  "missing component `b`"                                                    -- [s.fct.dom]
#guard err (sub {} (fn (rec []) (rec [val "x" int])) (fn (rec []) (rec [val "x" bool]))) ==
  "x: value types differ: int vs bool"                                       -- [s.fct.cod]
#guard ok (sub {} (.fct ["a"] [] (rec [typ "t" (V "a")]) [] (rec [val "x" (V "a")]))
  (fn (rec [typ "t" int]) (rec [val "x" int])))                              -- [s.fct.poly]
-- generative codomains: ∃ on the right is matched, ∃ on the left becomes rigid
#guard ok (sub {} (fn (rec []) (rec [typ "t" int]))
  (.fct [] [] (rec []) ["b"] (rec [typ "t" (V "b")])))                       -- [s.fct.gen.in]
#guard ok (sub {} (.fct [] [] (rec []) ["b"] (rec [typ "t" (V "b")]))
  (.fct [] [] (rec []) ["b'"] (rec [typ "t" (V "b'")])))                     -- [s.fct.gen.both]
#guard err (sub {} (.fct [] [] (rec []) ["b"] (rec [typ "t" (V "b")]))
  (fn (rec []) (rec [typ "t" int]))) == "t: types differ: b vs int"          -- [s.fct.gen.no]
#guard err (sub {} (.val int) (.typ int)) == "sort mismatch: [int] vs [= int]"  -- [s.sort.comp]
#guard err (sub {} (rec []) (fn (rec []) (rec []))) ==
  "sort mismatch: {} vs ∀[]. {} → ∃[]. {}"                                   -- [s.sort.rec]

/-! ### Application and operations -/

def Fid : Sig := .fct [] [("ρ", ["a"])] (opn [ia] "ρ") [] (opn [ia] "ρ")
#guard render (apply {} Fid (rec [ia, ib])) == "{a : [int], b : [int]}"     -- [app.ok]
#guard render (apply {} (.fct [] [] (rec []) ["b"] (rec [])) (rec [])) ==
  "error: generative codomain: unsupported in the prototype"                 -- [app.gen]
#guard render (apply {} (rec []) (rec [])) == "error: not a functor"         -- [app.notfct]
#guard render (apply {} Fid (rec [ib])) == "error: missing component `a`"    -- [app.fail]

#guard render (remove (rec [ia, ib]) "a") == "{b : [int]}"                   -- [rm.closed]
#guard render (remove (opn [ia, ib] "ρ") "a") == "{b : [int], ..ρ}"          -- [rm.open]
#guard render (remove (.str [ia] (.str [ib] (.rvar "ρ"))) "b") == "{a : [int], ..ρ}"  -- [rm.nested]
#guard render (remove (rec [ia]) "z") == "error: no component `z`"           -- [rm.missing]
-- `b` might be inside ρ, but removal only sees named components (L5)
#guard render (remove (opn [ia] "ρ") "b") == "error: no component `b`"       -- [rm.intail]
#guard render (remove (.val int) "a") == "error: not a structure"            -- [rm.notrec]

def Γe : Ctx := { rows := [("ρ", ["a", "b"]), ("σ", ["a", "b"])] }
#guard render (ext Γe (rec [ia]) (rec [ia])) == "error: `a` is on both sides"  -- [ext.both]
#guard render (ext Γe (opn [ia] "ρ") (opn [ib] "σ")) == "error: two tails (D4)"  -- [ext.two]
#guard render (ext Γe (opn [ia] "ρ") (rec [ib])) == "{a : [int], b : [int], ..ρ}"  -- [ext.left.ok]
#guard render (ext Γe (opn [ia] "ρ") (rec [ic])) ==
  "error: `ρ` is not known to lack [c]"                                      -- [ext.left.no]
#guard render (ext Γe (rec [ib]) (opn [ia] "ρ")) == "{a : [int], b : [int], ..ρ}"  -- [ext.right.ok]
#guard render (ext Γe (rec [ic]) (opn [ia] "ρ")) ==
  "error: `ρ` is not known to lack [c]"                                      -- [ext.right.no]
#guard render (ext {} (rec [ia]) (rec [ib])) == "{a : [int], b : [int]}"     -- [ext.closed]
#guard render (ext Γe (.str [ia] (.str [] (.rvar "ρ"))) (rec [ib])) ==
  "{a : [int], b : [int], ..ρ}"                                              -- [ext.nested]

end RowModules.ProtoRows.Coverage
