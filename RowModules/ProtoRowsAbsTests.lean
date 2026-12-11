import RowModules.ProtoRowsAbs

/-!
# Tests for stage 2b: abstract rows (`docs/prototype-plan.md`, P3)

Examples (`layer2.md` §7 Example 6, the C8 joins of §11) and branch coverage of the 2b code.
The 2b code is the row-component cases in `ProtoRows.lean` plus `ProtoRowsAbs.lean`.

## Inventory

* core, row components:
  * printing and variables: `[rc.str] [rc.ftv] [rc.frv] [rc.subst]`
  * roots: `[rc.croot.direct] [rc.croot.deep] [rc.croot.other] [rc.croot.notrow]
    [rc.rowroot.comp] [rc.rowroot.tail]`
  * well-formedness: `[rc.wf.ok] [rc.wf.notrow] [rc.wf.lacks]`
  * `nf` helpers: `[rc.flatten] [rc.occ] [rc.occ.none] [rc.comprows] [rc.comprows.closed]
    [rc.rootrows.order]`
  * join, glb, lub: `[rc.join.eq] [rc.join.differ] [rc.glb.eq] [rc.glb.ne] [rc.lub.eq]
    [rc.lub.ne]`
  * matching and subtyping: `[rc.m.comp] [rc.m.comp.notcomp] [rc.sub.eq] [rc.sub.ne]`
* `RSig` basics: `[rs.toStr] [renderR.ok] [renderR.err] [rs.wf.ok] [rs.wf.unrooted]
  [rs.wf.body] [rs.fresh]`
* `matchSolve`: `[ms.exact] [ms.level0] [ms.norows] [ms.nowit] [ms.solved] [ms.attemptfail]`
* `sealR` / `subR`: `[seal.comp] [seal.tail] [seal.fail] [seal.solve] [subR.ok] [subR.fail]
  [subR.rigid]`
* `RSig.nf`: `[nfR.collapse] [nfR.keep.comp] [nfR.keep.neg] [nfR.gc] [nfR.order]
  [nfR.merge] [nfR.canon]`
* `whereRow`: `[where.ok] [where.nocomp] [where.manifest] [where.partial] [where.notbound]
  [where.escapeT] [where.escapeR] [where.notrow] [where.wf] [where.lacks]`
* `removeR`: `[rm.anon] [rm.gc] [rm.unrooted] [rm.missing]`
* `Sig.adjacent`: `[adj.tail] [adj.rcomp] [adj.fct] [adj.shadow] [adj.other]`
* `meetR`: `[meet.typ] [meet.val] [meet.fct] [meet.rcomp] [meet.sort] [meet.flex.none]
  [meet.none.flex] [meet.flex.flex] [meet.flex.rigid] [meet.rigid.flex] [meet.rigid.same]
  [meet.rigid.diff] [meet.rigid.none] [meet.none.rigid] [meet.absorb.lacks]`
* `resolveRow` / `unifyRows`: `[resolve.chain] [unify.same.ok] [unify.same.differ]
  [unify.left.bind] [unify.left.fresh] [unify.left.differ] [unify.right.bind]
  [unify.right.differ] [unify.rigid.differ] [unify.occurs]`
* `joinR`: `[joinR.notrec] [joinR.share] [joinR.absorb] [joinR.closed] [joinR.rigid]
  [joinR.rcomp] [joinR.rcomp.differ] [joinR.lacks] [joinR.rigidlacks] [joinR.fct]
  [joinR.type] [joinR.exactfirst] [joinR.k2]`

## Findings (P3)

* **D8 extends to rule (ex) and sealing.** With the exact remainder,
  `{H : {a, b}} ≤ {H : {a}} ≤ ∃ρ#{a,b}.{H : {a, ..ρ}}`, but the first is not below the third,
  and N1 fails. Wherever the checker picks the witness (rule (ex), sealing), the exact remainder
  is tried first and the witness is otherwise solved from its bounds (`matchSolve`).
  Application keeps the exact remainder (D1). `[seal.solve]`, `[ms.solved]`.
* **The join's absorption needs the lacks constraints.** A flexible row absorbs only the labels
  it may contain. Constraints follow unification, and exact equations (shared row components)
  are solved before the record meets' sharing. Without these, J3 failed on 528 pairs with no
  functor involved. `[meet.absorb.lacks]`, `[joinR.exactfirst]`.
* On the 2b universe, these laws hold:
  * transitivity, N1 and J1;
  * J2, whenever the operands' rows occur only at positive tails (J4's proviso);
  * J3, except where functor components differ (Layer 1's caveat).

  See the laws at the end.
-/

namespace RowModules.ProtoRows.AbsTests
open RowModules.ProtoRows

def B (s : String) : Ty := .base s
def int := B "int"
def rec (fs : Fields) : Sig := .str fs .nil
def opn (fs : Fields) (ρ : String) : Sig := .str fs (.rvar ρ)
def v (l : String) (t : String) : String × Sig := (l, .val (B t))
def ia := v "a" "int"
def ib := v "b" "int"
def ix := v "x" "int"
def fn (d c : Sig) : Sig := .fct [] [] d [] c
def showφ (r : Except String (List (String × Ty) × List (String × Sig))) : String :=
  match r with
  | .ok (θ, φ) => toString (θ.map (fun (x, t) => s!"{x}:={t.toStr}") ++ φ.map (fun (x, s) => s!"{x}:={s.toStr}"))
  | .error e => s!"error: {e}"

/-! ## Example 6: `SERVER` (`layer2.md` §7) -/

def serve : String × Sig := ("serve", .val (.arr (B "req") (B "resp")))
def Reg (dom : Sig) : String × Sig := ("Register", fn dom (rec []))
def serverBody : Sig := rec [("internal", .rcomp (opn [] "ρ")), ("H", opn [serve] "ρ"), Reg (opn [serve] "ρ")]
def SERVER : RSig := { rows := [("ρ", ["serve"])], body := serverBody }
def internals : Fields := [v "metrics" "M", v "trace" "T"]
def Impl : Sig := rec [("internal", .rcomp (rec internals)), ("H", rec (serve :: internals)),
  Reg (rec (serve :: internals))]

#guard ok (SERVER.wf {})
-- the library seals; the row is found by lookup at its component
#guard showφ (sealR {} Impl SERVER) == "[ρ:={metrics : [M], trace : [T]}]"      -- [seal.comp]
-- a wrong implementation: `H` lacks `trace`
#guard showφ (sealR {} (rec [("internal", .rcomp (rec internals)), ("H", rec [serve, v "metrics" "M"]),
  Reg (rec (serve :: internals))]) SERVER) == "error: H: missing component `trace`"  -- [seal.fail]

-- the client: after unpacking, ρ is rigid
def Γc : Ctx := SERVER.ctx {}
def H : Sig := (serverBody.lookupPath ["H"]).getD .nil
def Register : Sig := (serverBody.lookupPath ["Register"]).getD .nil
def Timed : Sig := .fct [] [("σ", ["serve"])] (opn [serve] "σ") [] (opn [serve] "σ")
#guard render (apply Γc Timed H) == "{serve : [req → resp], ..ρ}"
-- the library gets its internals back through the middleware
#guard render (do apply Γc Register (← apply Γc Timed H)) == "{}"
-- clients cannot read, extend or forge the hidden row
#guard render (do let t ← apply Γc Timed H; pure ((t.lookupPath ["metrics"]).getD (rec [ix]))) == "{x : [int]}"
#guard render (do ext Γc (← apply Γc Timed H) (rec [v "metrics" "M"])) == "error: `ρ` is not known to lack [metrics]"
#guard render (apply Γc Register (rec [serve])) == "error: tail `..ρ` is not provided"

-- removing the component leaves an anonymous row, found by remainder at `H`
#guard renderR (removeR SERVER "internal") ==
  "∃[ϱ0#[serve]]. {H : {serve : [req → resp], ..ϱ0}, Register : ∀[]. {serve : [req → resp], ..ϱ0} → ∃[]. {}}"  -- [rm.anon]
#guard showφ (do let a ← removeR SERVER "internal"; sealR {} (rec [("H", rec (serve :: internals)), Reg (rec (serve :: internals))]) a) ==
  "[ϱ0:={metrics : [M], trace : [T]}]"                                       -- [seal.tail]
-- ... and removing `H` too leaves it unrooted (C6)
#guard renderR (do removeR (← removeR SERVER "internal") "H") ==
  "error: removing `H` leaves row `ϱ0` unrooted"                              -- [rm.unrooted]
-- `where row` makes the row transparent
#guard renderR (whereRow {} SERVER ["internal"] (rec internals)) ==
  "∃[]. {H : {metrics : [M], serve : [req → resp], trace : [T]}, Register : ∀[]. {metrics : [M], serve : [req → resp], trace : [T]} → ∃[]. {}, internal : [= {metrics : [M], trace : [T]}]}"  -- [where.ok]
#guard renderR (whereRow {} SERVER ["internal"] (rec [serve])) ==
  "error: `where row internal`: the argument already has `serve`"            -- [where.lacks]

/-! ## Joins with row sharing (C8, `layer2.md` §11) -/

def R (ρ : String) (fs : Fields) (n : String) : String × Sig := (n, fn (opn fs ρ) (rec []))
def A1 : RSig := { rows := [("ρ", ["a"])], body := rec [("H", opn [ia] "ρ"), R "ρ" [ia] "R"] }
def A2 : RSig := { rows := [("ρ", ["a"])], body := rec [("H", opn [ia] "ρ"), R "ρ" [ia] "G"] }
def A3 : RSig := { rows := [("ρ", ["a", "b"])], body := rec [("H", opn [ia, ib] "ρ"), R "ρ" [ia, ib] "R"] }
def closedH : RSig := { body := rec [("H", rec [ia, ib])] }

-- two views of one hidden row become one shared row
#guard renderR (joinR {} A1 A2) ==
  "∃[ϱ0#[a]]. {G : ∀[]. {a : [int], ..ϱ0} → ∃[]. {}, H : {a : [int], ..ϱ0}, R : ∀[]. {a : [int], ..ϱ0} → ∃[]. {}}"  -- [joinR.share]
-- `{a, b, ..ρ₁} \/ {a, ..ρ₂}`: ρ₂ absorbs `b`
#guard renderR (joinR {} A3 A2) ==
  "∃[ϱ0#[a, b]]. {G : ∀[]. {a : [int], b : [int], ..ϱ0} → ∃[]. {}, H : {a : [int], b : [int], ..ϱ0}, R : ∀[]. {a : [int], b : [int], ..ϱ0} → ∃[]. {}}"  -- [joinR.absorb]
-- a closed side is width-open: the row absorbs `b` and keeps a fresh tail
#guard renderR (joinR {} A1 closedH) ==
  "∃[ϱ0#[a, b]]. {H : {a : [int], b : [int], ..ϱ0}, R : ∀[]. {a : [int], b : [int], ..ϱ0} → ∃[]. {}}"  -- [joinR.closed]
-- a rigid tail is kept
#guard renderR (joinR { rows := [("κ", ["a", "b"])] } A1 { body := rec [("H", opn [ia, ib] "κ")] }) ==
  "∃[]. {H : {a : [int], b : [int], ..κ}, R : ∀[]. {a : [int], b : [int], ..κ} → ∃[]. {}}"  -- [joinR.rigid]
-- shared row components unify
#guard renderR (joinR {} { rows := [("ρ", ["a"])], body := rec [("r", .rcomp (opn [] "ρ")), ("H", opn [ia] "ρ")] }
  { body := rec [("r", .rcomp (rec [ix]))] }) ==
  "∃[]. {H : {a : [int], x : [int]}, r : [= {x : [int]}]}"                   -- [joinR.rcomp]
#guard renderR (joinR {} { body := rec [("r", .rcomp (rec [ix]))] } { body := rec [("r", .rcomp (rec [v "y" "int"]))] }) ==
  "error: rows {x : [int]} and {y : [int]} differ"                           -- [joinR.rcomp.differ]
-- a packed constraint is enforced on the solution
#guard renderR (joinR {} { rows := [("ρ", ["b"])], body := rec [("r", .rcomp (opn [] "ρ"))] }
  { body := rec [("r", .rcomp (rec [ib]))] }) == "error: abstract row `ρ` must lack `b`"  -- [joinR.lacks]
-- a rigid tail must lack what the abstract row it replaces lacks
#guard renderR (joinR { rows := [("κ", [])] } { rows := [("ρ", ["c"])], body := rec [("r", .rcomp (opn [] "ρ"))] }
  { body := rec [("r", .rcomp (opn [] "κ"))] }) == "error: `κ` is not known to lack [c]"  -- [joinR.rigidlacks]
#guard renderR (joinR {} { body := rec [("f", fn (rec []) (rec [ia]))] } { body := rec [("f", fn (rec []) (rec [ib]))] }) ==
  "error: functor components `f` differ"                                     -- [joinR.fct]
#guard renderR (joinR {} { body := rec [ia] } { body := rec [v "a" "bool"] }) ==
  "error: `a` is `int` in one signature and `bool` in the other"             -- [joinR.type]
#guard renderR (joinR {} { body := .val int } { body := rec [] }) == "error: join: not a structure"  -- [joinR.notrec] [renderR.err]
-- the case that needed "exact equations first" and "constraints follow equality"
#guard renderR (joinR {} { rows := [("ρ", ["a"])], body := rec [("H", opn [ia] "ρ"), ("r", .rcomp (opn [] "ρ"))] }
  { rows := [("ρ", ["a", "b"])], body := rec [("H", opn [ia, ib] "ρ"), ("r", .rcomp (opn [] "ρ"))] }) ==
  "∃[ϱ0#[a, b]]. {H : {a : [int], b : [int], ..ϱ0}, r : [= {..ϱ0}]}"          -- [joinR.exactfirst]
-- K2: without abstract rows, the 2b join is the 2a join
#guard [(([] : List String), rec [ia]), (["α"], rec [("t", .typ (.var "α")), ("x", .val (.var "α"))])].all fun (vs₁, s₁) =>
  [(([] : List String), rec [ib]), (["β"], rec [("t", .typ (.var "β")), ("y", .val (.var "β"))])].all fun (vs₂, s₂) =>
    renderR (joinR {} { tvars := vs₁, body := s₁ } { tvars := vs₂, body := s₂ }) ==
      renderA (join {} (vs₁, s₁) (vs₂, s₂))                                  -- [joinR.k2]

/-! ## Branch coverage: row components in the core -/

def rc (r : Sig) : Sig := .rcomp r
#guard (rc (opn [ix] "ρ")).toStr == "[= {x : [int], ..ρ}]"                   -- [rc.str]
#guard (rc (rec [("x", .val (.var "α"))])).ftv == ["α"]                      -- [rc.ftv]
#guard (rc (opn [] "ρ")).frv == ["ρ"]                                        -- [rc.frv]
#guard ((rc (opn [] "ρ")).subst [] [("ρ", rec [ix])]).flatten.toStr == "[= {x : [int]}]"  -- [rc.subst]
#guard (rc (opn [] "ρ")).compRoot "ρ" == some []                             -- [rc.croot.direct]
#guard (rec [("A", rec [("r", rc (opn [] "ρ"))])]).compRoot "ρ" == some ["A", "r"]  -- [rc.croot.deep]
#guard (rc (opn [] "σ")).compRoot "ρ" == none                                -- [rc.croot.other]
#guard (rc (.val int)).compRoot "ρ" == none                                  -- [rc.croot.notrow]
-- the component root wins over an earlier tail root
#guard (rec [("A", opn [] "ρ"), ("r", rc (opn [] "ρ"))]).rowRoot "ρ" == some ["r"]  -- [rc.rowroot.comp]
#guard (rec [("A", opn [] "ρ")]).rowRoot "ρ" == some ["A"]                   -- [rc.rowroot.tail]
#guard ok ((rc (opn [ix] "ρ")).wf { rows := [("ρ", ["x"])] })                -- [rc.wf.ok]
#guard err ((rc (.val int)).wf {}) == "a row component holds a row"          -- [rc.wf.notrow]
#guard err ((rc (opn [ix] "ρ")).wf { rows := [("ρ", [])] }) ==
  "`..ρ` sits next to [x], not covered by its lacks constraint"              -- [rc.wf.lacks]
#guard (rc (.str [] (.str [ix] .nil))).flatten.toStr == "[= {x : [int]}]"    -- [rc.flatten]
#guard (rc (opn [] "ρ")).occ "ρ" true == [true, false]                       -- [rc.occ]
#guard (rc (opn [] "σ")).occ "ρ" true == []                                  -- [rc.occ.none]
#guard (rec [("r", rc (opn [] "ρ"))]).compRows == ["ρ"]                      -- [rc.comprows]
#guard (rc (rec [ix])).compRows == []                                        -- [rc.comprows.closed]
#guard (rec [("A", opn [] "σ"), ("r", rc (opn [] "ρ"))]).rootRows == ["ρ", "σ"]  -- [rc.rootrows.order]
#guard renderA (join {} ([], rec [("r", rc (rec [ix]))]) ([], rec [("r", rc (rec [ix]))])) ==
  "∃[]. {r : [= {x : [int]}]}"                                               -- [rc.join.eq]
#guard renderA (join {} ([], rec [("r", rc (rec [ix]))]) ([], rec [("r", rc (rec [ia]))])) ==
  "error: row components `r` differ"                                         -- [rc.join.differ]
#guard render (glbS {} (rc (rec [ix])) (rc (rec [ix]))) == "[= {x : [int]}]"  -- [rc.glb.eq]
#guard render (glbS {} (rc (rec [ix])) (rc (rec [ia]))) == "error: no glb of different row components"  -- [rc.glb.ne]
#guard ((lubS (rc (rec [ix])) (rc (rec [ix]))).map Sig.toStr) == some "[= {x : [int]}]"  -- [rc.lub.eq]
#guard (lubS (rc (rec [ix])) (rc (rec [ia]))).isNone                         -- [rc.lub.ne]
#guard showφ (matchSig {} (rec [("r", rc (rec [ix, ia]))]) [] [("ρ", ["a"])] (rec [("r", rc (opn [ia] "ρ"))])) ==
  "[ρ:={x : [int]}]"                                                         -- [rc.m.comp]
#guard showφ (matchSig {} (rec [("r", rec [ix])]) [] [("ρ", [])] (rec [("r", rc (opn [] "ρ"))])) ==
  "error: `r` is not a row component"                                        -- [rc.m.comp.notcomp]
#guard ok (sub {} (rc (.str [ix] (.str [] .nil))) (rc (rec [ix])))           -- [rc.sub.eq]
-- row components are invariant: a wider row is not below
#guard err (sub {} (rc (rec [ix, ia])) (rc (rec [ix]))) ==
  "row components differ: [= {a : [int], x : [int]}] vs [= {x : [int]}]"     -- [rc.sub.ne]

/-! ## Branch coverage: `RSig`, sealing, subtyping -/

#guard SERVER.toStr.startsWith "∃[ρ#[serve]]. "                              -- [rs.toStr]
#guard renderR (.ok A1) == A1.toStr                                          -- [renderR.ok]
#guard renderR (.error "x") == "error: x"                                    -- [renderR.err]
#guard ok (A1.wf {})                                                         -- [rs.wf.ok]
#guard err (RSig.wf {} { rows := [("ρ", [])], body := rec [R "ρ" [] "R"] }) == "row `ρ` is not rooted"  -- [rs.wf.unrooted]
#guard err (RSig.wf {} { body := rec [("x", .val (.var "α"))] }) == "unbound type variable `α`"  -- [rs.wf.body]
#guard (RSig.freshen ["α"] ["ρ"] { tvars := ["α"], rows := [("ρ", [])], body := rec [("t", .typ (.var "α")), ("H", opn [] "ρ")] }).toStr ==
  "∃[α', ρ'#[]]. {H : {..ρ'}, t : [= α']}"                                   -- [rs.fresh]

def Rab : RSig := { rows := [("ρ", ["a", "b"])], body := rec [("H", opn [ia] "ρ")] }
#guard showφ (matchSolve {} (rec [("H", rec [ia])]) [] [("ρ", ["a", "b"])] Rab.body) == "[ρ:={}]"  -- [ms.exact]
#guard showφ (matchSolve { fctSearch := 0 } (rec [("H", rec [ia, ib])]) [] [("ρ", ["a", "b"])] Rab.body) ==
  "error: the argument already has `b`"                                      -- [ms.level0]
#guard showφ (matchSolve {} (rec []) [] [] (rec [ia])) == "error: missing component `a`"  -- [ms.norows]
#guard showφ (matchSolve {} (rec []) [] [("ρ", [])] (rec [("H", opn [] "ρ")])) == "error: no component `H`"  -- [ms.nowit]
-- exact `ρ := {b}` violates `ρ # b`; the solved witness `ρ := {}` works
#guard showφ (matchSolve {} (rec [("H", rec [ia, ib])]) [] [("ρ", ["a", "b"])] Rab.body) == "[ρ:={}]"  -- [ms.solved]
-- the codomain needs the row, so no witness helps
#guard showφ (matchSolve {} (rec [("H", rec [ia, ib]), ("G", fn (rec [ia, ib]) (rec []))]) [] [("ρ", ["a", "b"])]
  (rec [("H", opn [ia] "ρ"), ("G", fn (opn [ia] "ρ") (rec []))])) == "error: the argument already has `b`"  -- [ms.attemptfail]
#guard showφ (sealR {} (rec [("H", rec [ia, ib])]) Rab) == "[ρ:={}]"         -- [seal.solve]
#guard ok (subR {} { body := rec [("H", rec [ia, ib])] } Rab)                -- [subR.ok]
#guard err (subR {} { body := rec [] } Rab) == "no component `H`"            -- [subR.fail]
-- the left prefix is rigid: its own `ρ` is not the right's
#guard err (subR {} { rows := [("ρ", ["a"])], body := rec [("H", opn [ia] "ρ"), ("r", rc (opn [] "ρ"))] }
  { body := rec [("H", rec [ia]), ("r", rc (rec []))] }) == "r: row components differ: [= {..ρ}] vs [= {}]"  -- [subR.rigid]

/-! ## Branch coverage: normal form, `where row`, removal -/

-- a lone abstract row at positive tails collapses (`∃ρ.{a, ..ρ} ≡ {a}`)
#guard (RSig.nf Rab).toStr == "∃[]. {H : {a : [int]}}"                       -- [nfR.collapse]
#guard (RSig.nf { rows := [("ρ", [])], body := rec [("r", rc (opn [] "ρ"))] }).toStr == "∃[ϱ0#[]]. {r : [= {..ϱ0}]}"  -- [nfR.keep.comp]
#guard (RSig.nf A1).toStr == "∃[ϱ0#[a]]. {H : {a : [int], ..ϱ0}, R : ∀[]. {a : [int], ..ϱ0} → ∃[]. {}}"  -- [nfR.keep.neg]
#guard (RSig.nf { tvars := ["α"], rows := [("ρ", [])], body := rec [ia] }).toStr == "∃[]. {a : [int]}"  -- [nfR.gc]
-- rows ordered by root: component roots first
#guard (RSig.nf { rows := [("σ", []), ("ρ", [])], body := rec [("A", opn [] "σ"), ("r", rc (opn [] "ρ")),
  R "σ" [] "S"] }).toStr ==
  "∃[ϱ0#[], ϱ1#[]]. {A : {..ϱ1}, S : ∀[]. {..ϱ1} → ∃[]. {}, r : [= {..ϱ0}]}"  -- [nfR.order]
#guard (RSig.nf { rows := [("ρ", ["b"]), ("ρ", ["a"])], body := rec [("r", rc (opn [] "ρ"))] }).toStr ==
  "∃[ϱ0#[a, b]]. {r : [= {..ϱ0}]}"                                           -- [nfR.merge]
#guard (RSig.nf { rows := [("π", ["a"])], body := A1.body.subst [] [("ρ", .rvar "π")] }).toStr == (RSig.nf A1).toStr  -- [nfR.canon]

#guard renderR (whereRow {} SERVER ["nope"] (rec [])) == "error: no row component `nope`"  -- [where.nocomp]
#guard renderR (whereRow {} { body := rec [("r", rc (rec [ix]))] } ["r"] (rec [])) ==
  "error: row component `r` is not abstract"                                -- [where.manifest]
#guard renderR (whereRow {} { rows := [("ρ", ["x"])], body := rec [("r", rc (opn [ix] "ρ"))] } ["r"] (rec [])) ==
  "error: row component `r` is not abstract"                                 -- [where.partial]
#guard renderR (whereRow { rows := [("κ", [])] } { body := rec [("r", rc (opn [] "κ"))] } ["r"] (rec [])) ==
  "error: row component `r` is not abstract"                                 -- [where.notbound]
#guard renderR (whereRow {} { tvars := ["α"], rows := [("ρ", [])], body := rec [("t", .typ (.var "α")), ("r", rc (opn [] "ρ"))] }
  ["r"] (rec [("x", .val (.var "α"))])) == "error: `α` would escape its scope"  -- [where.escapeT]
#guard renderR (whereRow {} { rows := [("ρ", []), ("σ", [])], body := rec [("r", rc (opn [] "ρ")), ("s", rc (opn [] "σ"))] }
  ["r"] (opn [] "σ")) == "error: `σ` would escape its scope"                 -- [where.escapeR]
#guard renderR (whereRow {} SERVER ["internal"] (.val int)) == "error: `where row` needs a row"  -- [where.notrow]
#guard renderR (whereRow {} SERVER ["internal"] (rec [("x", .val (.var "γ"))])) == "error: unbound type variable `γ`"  -- [where.wf]

#guard renderR (removeR { rows := [("ρ", [])], body := rec [("r", rc (opn [] "ρ")), ia] } "r") == "∃[]. {a : [int]}"  -- [rm.gc]
#guard renderR (removeR A1 "zz") == "error: no component `zz`"              -- [rm.missing]

/-! ## Branch coverage: the join's machinery -/

#guard (opn [ia] "ρ").adjacent "ρ" == ["a"]                                  -- [adj.tail]
#guard (rc (opn [ix] "ρ")).adjacent "ρ" == ["x"]                             -- [adj.rcomp]
#guard (fn (opn [ia] "ρ") (opn [ib] "ρ")).adjacent "ρ" == ["a", "b"]         -- [adj.fct]
#guard (Sig.fct [] [("ρ", [])] (opn [ia] "ρ") [] (rec [])).adjacent "ρ" == []  -- [adj.shadow]
#guard (Sig.val int).adjacent "ρ" == []                                      -- [adj.other]

def runMeet (Γ : Ctx) (flex : List (String × List String)) (a b : Sig) : String :=
  match (meetR Γ flex [] a b).run {} with
  | .ok (m, st) =>
    s!"{m.toStr} | eqs {st.out.eqs.length} fcts {st.out.fcts.length} rcs {st.out.rcs.length} | " ++
      toString (st.reqs.map fun (x, k, t) => s!"{x}≐{(Sig.str k (tailSig t)).toStr}")
  | .error e => s!"error: {e}"
#guard runMeet {} [] (.typ int) (.typ int) == "[= int] | eqs 1 fcts 0 rcs 0 | []"  -- [meet.typ]
#guard runMeet {} [] (.val int) (.val int) == "[int] | eqs 1 fcts 0 rcs 0 | []"  -- [meet.val]
#guard runMeet {} [] (fn (rec []) (rec [])) (fn (rec []) (rec [])) == "∀[]. {} → ∃[]. {} | eqs 0 fcts 1 rcs 0 | []"  -- [meet.fct]
#guard runMeet {} [] (rc (rec [])) (rc (rec [])) == "[= {}] | eqs 0 fcts 0 rcs 1 | []"  -- [meet.rcomp]
#guard runMeet {} [] (.val int) (.typ int) == "error: component `` has different sorts"  -- [meet.sort]
#guard runMeet {} [("ρ", [])] (opn [ia] "ρ") (rec [ib]) ==
  "{a : [int], b : [int], ..ϱ'0} | eqs 0 fcts 0 rcs 0 | [ρ≐{b : [int], ..ϱ'0}]"  -- [meet.flex.none]
#guard runMeet {} [("ρ", [])] (rec [ib]) (opn [ia] "ρ") ==
  "{a : [int], b : [int], ..ϱ'0} | eqs 0 fcts 0 rcs 0 | [ρ≐{b : [int], ..ϱ'0}]"  -- [meet.none.flex]
#guard runMeet {} [("ρ", []), ("σ", [])] (opn [ia] "ρ") (opn [ib] "σ") ==
  "{a : [int], b : [int], ..ϱ'0} | eqs 0 fcts 0 rcs 0 | [ρ≐{b : [int], ..ϱ'0}, σ≐{a : [int], ..ϱ'0}]"  -- [meet.flex.flex]
#guard runMeet { rows := [("κ", ["a", "b"])] } [("ρ", [])] (opn [ia] "ρ") (opn [ib] "κ") ==
  "{a : [int], b : [int], ..κ} | eqs 0 fcts 0 rcs 0 | [ρ≐{b : [int], ..κ}]"  -- [meet.flex.rigid]
#guard runMeet { rows := [("κ", ["a", "b"])] } [("ρ", [])] (opn [ib] "κ") (opn [ia] "ρ") ==
  "{a : [int], b : [int], ..κ} | eqs 0 fcts 0 rcs 0 | [ρ≐{b : [int], ..κ}]"  -- [meet.rigid.flex]
#guard runMeet { rows := [("κ", ["a", "b"])] } [] (opn [ia] "κ") (opn [ib] "κ") ==
  "{a : [int], b : [int], ..κ} | eqs 0 fcts 0 rcs 0 | []"                    -- [meet.rigid.same]
#guard runMeet { rows := [("κ", []), ("μ", [])] } [] (opn [] "κ") (opn [] "μ") ==
  "error: different row tails `..κ` and `..μ`"                               -- [meet.rigid.diff]
#guard runMeet { rows := [("κ", ["a"])] } [] (opn [ia] "κ") (rec [ib]) == "error: `κ` is not known to lack [b]"  -- [meet.rigid.none]
#guard runMeet { rows := [("κ", ["a"])] } [] (rec [ib]) (opn [ia] "κ") == "error: `κ` is not known to lack [b]"  -- [meet.none.rigid]
-- ρ # b: `b` stays next to the row instead of being absorbed
#guard runMeet {} [("ρ", ["a", "b"])] (opn [ia] "ρ") (rec [ib]) ==
  "{a : [int], b : [int], ..ϱ'0} | eqs 0 fcts 0 rcs 0 | [ρ≐{..ϱ'0}]"        -- [meet.absorb.lacks]

def runUnify (flex : List String) (φ : List (String × Fields × Option String))
    (a b : Fields × Option String) : String :=
  match (unifyRows flex φ a b).run {} with
  | .ok ((φ', ps), _) => s!"{φ'.map fun (x, k, t) => s!"{x}:={(Sig.str k (tailSig t)).toStr}"} pairs {ps.length}"
  | .error e => s!"error: {e}"
#guard (resolveRow [("ρ", [ia], some "σ"), ("σ", [ib], none)] [] (some "ρ")).2 == none  -- [resolve.chain]
#guard ((resolveRow [("ρ", [ia], some "σ"), ("σ", [ib], none)] [] (some "ρ")).1.map (·.1)) == ["a", "b"]
#guard runUnify [] [] ([ia], some "κ") ([ia], some "κ") == "[] pairs 1"      -- [unify.same.ok]
#guard runUnify [] [] ([ia], none) ([ib], none) == "error: rows {a : [int]} and {b : [int]} differ"  -- [unify.same.differ]
#guard runUnify ["ρ"] [] ([], some "ρ") ([ib], none) == "[ρ:={b : [int]}] pairs 0"  -- [unify.left.bind]
#guard runUnify ["ρ", "σ"] [] ([ia], some "ρ") ([ib], some "σ") == "[σ:={a : [int], ..ϱ'0}, ρ:={b : [int], ..ϱ'0}] pairs 0"  -- [unify.left.fresh]
#guard runUnify ["ρ"] [] ([ia], some "ρ") ([ib], none) == "error: rows {a : [int], ..ρ} and {b : [int]} differ"  -- [unify.left.differ]
#guard runUnify ["σ"] [] ([ia], none) ([], some "σ") == "[σ:={a : [int]}] pairs 0"  -- [unify.right.bind]
#guard runUnify ["σ"] [] ([], none) ([ib], some "σ") == "error: rows {} and {b : [int], ..σ} differ"  -- [unify.right.differ]
#guard runUnify [] [] ([], some "κ") ([], some "μ") == "error: rows {..κ} and {..μ} differ"  -- [unify.rigid.differ]
#guard runUnify ["ρ"] [] ([], some "ρ") ([("f", fn (opn [] "ρ") (rec []))], none) ==
  "error: row `ρ` occurs in its own solution"                                -- [unify.occurs]

/-! ## Laws on all small abstract signatures (stage 2b)

The universe has 51 abstract signatures over `H` (a record), `R` (a functor using the row) and
`r` (a row component). Each is built from a row `ρ` with two choices of constraint. -/

def univ : Array RSig := Id.run do
  let hs : List (Option Sig) := [none, some (opn [ia] "ρ"), some (opn [ia, ib] "ρ"), some (rec [ia]), some (rec [ia, ib])]
  let rs : List (Option Sig) := [none, some (fn (opn [] "ρ") (rec [])), some (fn (opn [ia] "ρ") (rec []))]
  let cs : List (Option Sig) := [none, some (rc (opn [] "ρ")), some (rc (rec [ix]))]
  let mut out := #[]
  for h in hs do
    for r in rs do
      for c in cs do
        let body := rec ((h.map fun s => [("H", s)]).getD [] ++ (r.map fun s => [("R", s)]).getD [] ++
          (c.map fun s => [("r", s)]).getD [])
        for L in [["a"], ["a", "b"]] do
          let a : RSig := if body.frv.contains "ρ" then { rows := [("ρ", L)], body } else { body }
          if ok (a.wf {}) && !(out.any fun x => x.toStr == a.toStr) then out := out.push a
  return out

def n := univ.size
def idx := List.range n
def M : Array (Array Bool) := univ.map fun a => univ.map fun b => ok (subR {} a b)
def posOnly (a : RSig) : Bool := a.rows.all fun (ρ, _) => (a.body.occ ρ true).all id

#guard n == 51
-- reflexive and transitive
#guard idx.all fun i => M[i]![i]!
#guard idx.all fun i => idx.all fun j => !M[i]![j]! || idx.all fun k => !M[j]![k]! || M[i]![k]!
-- nf: equivalent, idempotent; N1 and its converse
#guard univ.all fun a => ok (subR {} a a.nf) && ok (subR {} a.nf a) && a.nf.nf.toStr == a.nf.toStr
#guard idx.all fun i => idx.all fun j => (M[i]![j]! && M[j]![i]!) == (univ[i]!.nf.toStr == univ[j]!.nf.toStr)
-- J1; J2 when the rows occur only at positive tails; J3 except for functor components
#guard idx.all fun i => idx.all fun j =>
  match joinR {} univ[i]! univ[j]! with
  | .ok r =>
    ok (subR {} r univ[i]!) && ok (subR {} r univ[j]!) &&
    (!(posOnly univ[i]! && posOnly univ[j]!) ||
      idx.all fun k => !(M[k]![i]! && M[k]![j]!) || ok (subR {} univ[k]! r))
  | .error e =>
    (e.splitOn "functor components").length > 1 || idx.all fun k => !(M[k]![i]! && M[k]![j]!)
-- J2 does fail when a shared row occurs at an invariant or negative position (as J4 says)
#guard idx.any fun i => idx.any fun j =>
  match joinR {} univ[i]! univ[j]! with
  | .ok r => idx.any fun k => M[k]![i]! && M[k]![j]! && !(ok (subR {} univ[k]! r))
  | .error _ => false

end RowModules.ProtoRows.AbsTests
