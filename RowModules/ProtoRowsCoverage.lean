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
* free variables (P2.1): `[fv.ty] [ftv.comp] [ftv.str] [ftv.row] [ftv.fct] [frv.rvar] [frv.str]
  [frv.comp] [frv.fct]`
* `fresh` / `freshen`: `[fresh.free] [fresh.prime] [fresh.twice] [freshen.keep] [freshen.rename]
  [freshen.distinct]`
* `Sig.renameBinders`: `[ren.none] [ren.as] [ren.bs] [ren.rs] [ren.notfct] [ren.as.vs.bs]`
* `Sig.subst`: `[sub.val] [sub.typ] [sub.str] [sub.nil] [sub.rvar.hit] [sub.rvar.miss]
  [sub.fct.as] [sub.fct.bs] [sub.fct.rs] [sub.fct.free] [sub.capture.t] [sub.capture.r]
  [sub.capture.bs] [sub.capture.viarow]`
* `Ctx.lacks`: `[lacks.empty] [lacks.none] [lacks.one] [lacks.union] [lacks.short]`
* `rowLacks`: `[rl.notrec] [rl.label] [rl.tail.ok] [rl.tail.no] [rl.closed]`
* `Sig.lookupPath`: `[lp.nil] [lp.hit] [lp.deep] [lp.miss] [lp.notrec] [lp.nested]`
* `Sig.firstRoot`: `[root.top] [root.deep] [root.order] [root.none] [root.notrec] [root.nofct]
  [root.nested]`
* `Sig.typeRoot`: `[troot.direct] [troot.deep] [troot.other] [troot.manifest] [troot.order]
  [troot.val] [troot.nofct]`
* `Sig.wf`: `[wf.val] [wf.typ] [wf.rec] [wf.dup] [wf.field] [wf.tail.ok] [wf.tail.no]
  [wf.fct.ok] [wf.fct.dom] [wf.fct.cod] [wf.fct.unrooted] [wf.fct.nofct] [wf.bare]
  [wf.scope.t] [wf.scope.r] [wf.scope.as] [wf.scope.bs] [wf.scope.bs.dom] [wf.scope.rs]`
* `matchSig`:
  * rows: `[m.row.unrooted] [m.row.nopath] [m.row.notrec] [m.row.top.notrec] [m.row.missing]
    [m.row.rem.closed] [m.row.rem.open] [m.row.deep] [m.row.two] [m.row.second.ok]
    [m.row.second.no]`
  * types: `[m.ty.unrooted] [m.ty.unused] [m.ty.nocomp] [m.ty.val] [m.ty.ok]`
  * lacks: `[m.lacks.label] [m.lacks.tail] [m.lacks.first]`
  * check: `[m.check]`
* `sub`:
  * components: `[s.val.eq] [s.val.ne] [s.typ.eq] [s.typ.ne]`
  * records: `[s.rec.width] [s.rec.missing] [s.rec.deep] [s.rec.tail.none] [s.rec.tail.same]
    [s.rec.tail.no] [s.rec.tail.other]`
  * functors: `[s.fct.ok] [s.fct.dom] [s.fct.cod] [s.fct.poly] [s.fct.gen.in] [s.fct.gen.both]
    [s.fct.gen.no] [s.fct.shadow.as] [s.fct.shadow.bs] [s.fct.shadow.rs] [s.fct.samenames]`
  * other: `[s.sort.comp] [s.sort.rec]`
  * experimental witness search (`Ctx.fctSearch`, D8): `[s.search.off] [s.search.found]
    [s.search.none] [s.search.norows] [s.search.level2] [subrems.closed] [subrems.open]
    [subrems.alts] [subrems.notrec] [choices.empty] [choices.two] [cnt.tail] [cnt.other]
    [cnt.nested] [cnt.fct] [cnt.comp] [s.search.level3] [s.search.level3.fail]`
  * option 1″ (D8): `glbS`: `[glb.val.eq] [glb.val.ne] [glb.typ.eq] [glb.typ.ne] [glb.fct.mono]
    [glb.fct.poly.eq] [glb.fct.poly.ne] [glb.str.union] [glb.str.common] [glb.str.tail.same]
    [glb.str.tail.ne] [glb.str.tail.left] [glb.str.tail.left.no] [glb.str.tail.right]
    [glb.str.tail.right.no] [glb.sort] [glb.dup]`; `lubS`: `[lub.val.eq] [lub.val.ne]
    [lub.typ.eq] [lub.typ.ne] [lub.fct.mono] [lub.fct.nodomglb] [lub.fct.poly.eq]
    [lub.fct.poly.ne] [lub.str] [lub.str.tail.same] [lub.str.tail.diff] [lub.sort] [lub.dup]`;
    `glb`: `[glbl.nil] [glbl.one] [glbl.many]`; `collect`: `[col.left] [col.tail]
    [col.tail.same] [col.right] [col.rigid] [col.fct.swap] [col.common] [col.other] [col.dup]`;
    `solveRow`: `[solve.none] [solve.labels] [solve.tail] [solve.twotails] [solve.noglb]`
* `applyEx` / `apply`: `[app.ok] [app.gen] [app.notfct] [app.fail] [appx.gen] [appx.fresh]
  [appx.capture.arg]`
* `remove`: `[rm.closed] [rm.open] [rm.nested] [rm.missing] [rm.intail] [rm.notrec]`
* `ext`: `[ext.both] [ext.two] [ext.left.ok] [ext.left.no] [ext.right.ok] [ext.right.no]
  [ext.closed] [ext.nested]`
* `diff`: `[diff.closed] [diff.keep.tail] [diff.same.tail] [diff.other.tail] [diff.left.closed]
  [diff.notrec]`
* `override`: `[ov.closed] [ov.left.ok] [ov.left.no] [ov.right.ok] [ov.right.no] [ov.two]
  [ov.bias]`
* `withS`: `[with.closed] [with.override] [with.add.ok] [with.add.no] [with.override.open]
  [with.tail]`
* `renderEx`: `[renderx.ok] [renderx.err]`
* `nf` (P2.6):
  * `Sig.flatten`: `[flatten.str] [flatten.err] [flatten.fct] [flatten.other]`
  * `Sig.occ`: `[occ.tail] [occ.other] [occ.field] [occ.dom.flip] [occ.shadow] [occ.comp]`
  * `Sig.rootTypes` / `Sig.rootRows`: `[rt.typ] [rt.str] [rt.other] [rr.tail] [rr.closed]
    [rr.nested] [rr.other]`
  * `inertRow`: `[inert.yes] [inert.dom.neg] [inert.cod.pos]`
  * `Sig.nfCore`: `[nf.collapse.dom] [nf.collapse.codneg] [nf.keep.poly] [nf.keep.domneg]
    [nf.gc.as] [nf.gc.bs] [nf.order.as] [nf.order.unrooted] [nf.order.rs] [nf.constraint]
    [nf.inner] [nf.nonfct]`
  * `Sig.canon`: `[nf.canon] [nf.canon.depth]`
  * `ASig.nf`, `subA`: `[nfa.gc] [nfa.order] [nfa.canon] [suba.ok] [suba.no] [suba.rigid]
    [suba.fresh]`
  * properties on all samples: `[nf.equiv] [nf.idem] [n1.inert] [n1.codneg] [n1.notequiv]
    [n1.domneg]`
* join (P2.7):
  * `Ty.res`: `[res.chain] [res.free] [res.arr]`
  * `unify`: `[unify.same] [unify.vv.l] [unify.vv.r] [unify.vv.rigid] [unify.bind.l]
    [unify.bind.r] [unify.occurs.l] [unify.occurs.r] [unify.rigid.l] [unify.rigid.r]
    [unify.base] [unify.base.clash] [unify.arr] [unify.shape] [unify.res]`
  * `meetSig` / `join`: `[join.disjoint] [join.share] [join.manifest] [join.clash] [join.path]
    [join.occurs] [join.sort] [join.deep] [join.val] [join.rigid] [join.fct.ok]
    [join.fct.nounify] [join.fct.theta] [join.rename] [join.notrec] [join.tail.same]
    [join.tail.same.no] [join.tail.left] [join.tail.left.no] [join.tail.right]
    [join.tail.right.no] [join.tail.diff] [join.tail.deep] [join.j1]`
  * `renderA`: `[rendera.ok] [rendera.err]`

## Findings (P1)

* `Sig.wf` silently accepted a bare row (`.nil`, `.rvar ρ`) in signature position, also as a
  field. It is now rejected: `[wf.bare]`.
* `sub` reported a sort mismatch (`[int]` vs `[= int]`, record vs functor) as "not a
  structure". It now says "sort mismatch": `[s.sort.comp]`, `[s.sort.rec]`.
* `matchSig` reported a non-record at a row root as "not a structure" without a path. It now
  names the component: `[m.row.notrec]`, `[m.row.top.notrec]`.
* **Soundness bugs (P2.1), fixed:** functor subtyping put the target's binders into Γ under
  their own names, so a binder could be confused with an outer variable of the same name.
  `∀.{t : [= a]} → {}  ≤  ∀a.{t : [= a]} → {}` with an outer `a` was accepted
  (`[s.fct.shadow.as]`), and so was a fresh `∃b` result against an outer `b`
  (`[s.fct.shadow.bs]`). Substitution could also capture. Binders are now renamed apart.
* `Sig.wf` did not check scopes: unbound type and row variables are now rejected
  (`[wf.scope.*]`).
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
-- capture: substituting x := a under a binder `a` renames the binder
#guard ((Sig.fct ["a"] [] (rec [typ "t" (V "a")]) [] (rec [val "y" (V "x")])).subst
  [("x", V "a")] []).toStr == "∀[a']. {t : [= a']} → ∃[]. {y : [a]}"          -- [sub.capture.t]
#guard ((Sig.fct [] [("σ", [])] (opn [] "σ") [] (rec [("R", opn [] "ρ")])).subst
  [] [("ρ", opn [] "σ")]).toStr ==
  "∀[σ'#[]]. {..σ'} → ∃[]. {R : {..σ}}"                                      -- [sub.capture.r]
#guard ((Sig.fct [] [] (rec []) ["b"] (rec [typ "t" (V "b"), val "y" (V "x")])).subst
  [("x", V "b")] []).toStr == "∀[]. {} → ∃[b']. {t : [= b'], y : [b]}"       -- [sub.capture.bs]
-- a row's free type variables count too
#guard ((Sig.fct ["a"] [] (rec [typ "t" (V "a")]) [] (rec [("R", opn [] "ρ")])).subst
  [] [("ρ", rec [val "z" (V "a")])]).toStr ==
  "∀[a']. {t : [= a']} → ∃[]. {R : {z : [a]}}"                               -- [sub.capture.viarow]

/-! ### Free variables, fresh names, renaming (P2.1) -/

#guard (V "a" ⇒ int ⇒ V "b").fv == ["a", "b"]                                -- [fv.ty]
#guard (Sig.typ (V "a")).ftv == ["a"]                                        -- [ftv.comp]
#guard (opn [val "x" (V "a")] "ρ").ftv == ["a"]                              -- [ftv.str]
#guard (Sig.rvar "ρ").ftv == []                                              -- [ftv.row]
-- as bound in domain and codomain, bs only in the codomain
#guard (Sig.fct ["a"] [] (rec [typ "t" (V "a"), val "x" (V "b")]) ["b"]
  (rec [val "y" (V "a"), val "z" (V "b"), val "w" (V "c")])).ftv == ["b", "c"]  -- [ftv.fct]
#guard (Sig.rvar "ρ").frv == ["ρ"]                                           -- [frv.rvar]
#guard (rec [("A", opn [] "ρ")]).frv == ["ρ"]                                -- [frv.str]
#guard (Sig.val (V "a")).frv == []                                           -- [frv.comp]
#guard (Sig.fct [] [("ρ", [])] (opn [] "ρ") [] (opn [] "σ")).frv == ["σ"]    -- [frv.fct]

#guard fresh ["b"] "a" == "a"                                                -- [fresh.free]
#guard fresh ["a"] "a" == "a'"                                               -- [fresh.prime]
#guard fresh ["a", "a'"] "a" == "a''"                                        -- [fresh.twice]
#guard freshen ["z"] [] ["a"] == (["a"], [])                                 -- [freshen.keep]
#guard freshen ["a"] [] ["a", "b"] == (["a'", "b"], [("a", "a'")])           -- [freshen.rename]
-- the fresh name avoids the other binders too
#guard freshen ["a"] [] ["a", "a'"] == (["a''", "a'"], [("a", "a''")])       -- [freshen.distinct]

def fR : Sig := .fct ["a"] [("ρ", [])] (opn [typ "t" (V "a")] "ρ") ["b"]
  (opn [typ "u" (V "b"), val "x" (V "a")] "ρ")
#guard (fR.renameBinders ["z"] ["σ"]).toStr == fR.toStr                      -- [ren.none]
#guard (fR.renameBinders ["a"] []).toStr ==
  "∀[a', ρ#[]]. {t : [= a'], ..ρ} → ∃[b]. {u : [= b], x : [a'], ..ρ}"        -- [ren.as]
#guard (fR.renameBinders ["b"] []).toStr ==
  "∀[a, ρ#[]]. {t : [= a], ..ρ} → ∃[b']. {u : [= b'], x : [a], ..ρ}"        -- [ren.bs]
#guard (fR.renameBinders [] ["ρ"]).toStr ==
  "∀[a, ρ'#[]]. {t : [= a], ..ρ'} → ∃[b]. {u : [= b], x : [a], ..ρ'}"      -- [ren.rs]
#guard ((Sig.val int).renameBinders ["a"] ["ρ"]).toStr == "[int]"            -- [ren.notfct]
-- renaming `a` must not pick `a'` when a codomain binder is already called `a'`
#guard ((Sig.fct ["a"] [] (rec [typ "t" (V "a")]) ["a'"]
    (rec [val "x" (V "a"), typ "u" (V "a'")])).renameBinders ["a"] []).toStr ==
  "∀[a'']. {t : [= a'']} → ∃[a']. {u : [= a'], x : [a'']}"                   -- [ren.as.vs.bs]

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
#guard err ((Sig.val (V "a")).wf {}) == "unbound type variable `a`"          -- [wf.scope.t]
#guard err ((opn [] "ρ").wf {}) == "unbound row variable `ρ`"                -- [wf.scope.r]
#guard ok ((Sig.fct ["a"] [] (rec [typ "t" (V "a")]) [] (rec [val "x" (V "a")])).wf {})  -- [wf.scope.as]
#guard ok ((Sig.fct [] [] (rec []) ["b"] (rec [typ "t" (V "b")])).wf {})     -- [wf.scope.bs]
-- codomain binders are not in scope in the domain
#guard err ((Sig.fct [] [] (rec [val "x" (V "b")]) ["b"] (rec [typ "t" (V "b")])).wf {}) ==
  "unbound type variable `b`"                                                -- [wf.scope.bs.dom]
#guard ok ((Sig.fct [] [("ρ", [])] (opn [] "ρ") [] (opn [] "ρ")).wf {})      -- [wf.scope.rs]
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
#guard showM (matchSig {} (rec []) ["z"] [] (rec [])) == "[z:=int] []"       -- [m.ty.unused]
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
-- outer rigid `a` vs the target's own binder `a`: not the same type
#guard err (sub { tvars := ["a"] } (fn (rec [typ "t" (V "a")]) (rec []))
  (.fct ["a"] [] (rec [typ "t" (V "a")]) [] (rec []))) ==
  "t: types differ: a' vs a"                                                 -- [s.fct.shadow.as]
-- a fresh abstract result type is not the outer `b`
#guard err (sub { tvars := ["b"] } (.fct [] [] (rec []) ["b"] (rec [typ "t" (V "b")]))
  (fn (rec []) (rec [typ "t" (V "b")]))) == "t: types differ: b' vs b"       -- [s.fct.shadow.bs]
-- outer rigid row ρ vs the target's own binder ρ
#guard err (sub { rows := [("ρ", [])] } (fn (opn [] "ρ") (rec []))
  (.fct [] [("ρ", [])] (opn [] "ρ") [] (rec []))) ==
  "tail `..ρ` is not provided"                                               -- [s.fct.shadow.rs]
-- the same binder names on both sides are fine
#guard ok (sub {} (.fct ["a"] [("ρ", [])] (opn [typ "t" (V "a")] "ρ") [] (opn [] "ρ"))
  (.fct ["a"] [("ρ", [])] (opn [typ "t" (V "a")] "ρ") [] (opn [] "ρ")))      -- [s.fct.samenames]
def Fwide : Sig := .fct [] [("π", ["a", "b"])] (opn [ia] "π") [] (opn [ib] "π")
def Fnarrow : Sig := .fct [] [("π", ["a"])] (opn [ia] "π") [] (rec [])
#guard err (sub { fctSearch := 0 } Fwide Fnarrow) == "`π` is not known to lack [a, b]"  -- [s.search.off]
#guard ok (sub { fctSearch := 1 } Fwide Fnarrow)                          -- [s.search.found]
-- no sub-remainder helps when the codomain needs the row
#guard err (sub { fctSearch := 1 } Fwide
  (.fct [] [("π", ["a"])] (opn [ia] "π") [] (opn [] "π"))) ==
  "`π` is not known to lack [a, b]"                                          -- [s.search.none]
-- without row variables there is nothing to search
#guard err (sub { fctSearch := 1 } (fn (rec [ia, ib]) (rec [])) (fn (rec [ia]) (rec []))) ==
  "missing component `b`"                                                    -- [s.search.norows]
def sortedStrs (xs : List Sig) : List String := (xs.map Sig.toStr).toArray.qsort (· < ·) |>.toList
#guard sortedStrs (subRemsWith (fun _ => []) (rec [ia, ib])) ==
  ["{a : [int], b : [int]}", "{a : [int]}", "{b : [int]}", "{}"]             -- [subrems.closed]
#guard sortedStrs (subRemsWith (fun _ => []) (opn [ia] "ρ")) ==
  ["{..ρ}", "{a : [int], ..ρ}", "{a : [int]}", "{}"]                         -- [subrems.open]
-- level 2: a kept field may also take an alternative component
#guard sortedStrs (subRemsWith (fun _ => [rec []]) (rec [("b", rec [ia])])) ==
  ["{b : {a : [int]}}", "{b : {}}", "{}"]                                    -- [subrems.alts]
#guard sortedStrs (subRemsWith (fun _ => []) (.val int)) == ["[int]"]        -- [subrems.notrec]
-- the supertype witness comes from the target: found at level 2 only
def bE : Sig := rec []
def Hc (fs : Fields) : String × Sig := ("H", .fct [] [] (opn fs "π") [] (rec []))
def Fx : Sig := .fct [] [("π", ["a"])] (opn [ia] "π") [] (rec [("X", opn [] "π"), Hc []])
def Fy : Sig := .fct [] [("π", ["a", "b"])] (opn [ia, ("b", rec [ia])] "π") []
  (rec [("X", opn [("b", bE)] "π"), Hc [("b", bE)]])
#guard err (sub { fctSearch := 1 } Fx Fy) == "H: b: missing component `a`" &&
  ok (sub { fctSearch := 2 } Fx Fy)                                          -- [s.search.level2]
def tgt : Sig := .fct [] [("π", [])] (opn [("b", bE)] "π") []
  (rec [("K", rec [("b", .val int)]), ("X", .str [] (opn [("b", rec [ia])] "π"))])
#guard sortedStrs (tgt.compsNextTo ["π"] "b") == ["{a : [int]}", "{}"]        -- [cnt.tail]
#guard (tgt.compsNextTo ["π"] "b").length == 2  -- [cnt.fct] (domain and codomain)
#guard ((rec [("A", opn [("b", bE)] "π")]).compsNextTo ["π"] "b").length == 1  -- [cnt.nested]
#guard (tgt.compsNextTo ["σ"] "b").isEmpty                                   -- [cnt.other]
#guard ((Sig.val int).compsNextTo ["π"] "b").isEmpty                         -- [cnt.comp]
#guard choices ([] : List (List Nat)) == [[]]                                -- [choices.empty]
#guard choices [[1, 2], [3]] == [[1, 3], [2, 3]]                             -- [choices.two]
#guard err (sub {} (.val int) (.typ int)) == "sort mismatch: [int] vs [= int]"  -- [s.sort.comp]
#guard err (sub {} (rec []) (fn (rec []) (rec []))) ==
  "sort mismatch: {} vs ∀[]. {} → ∃[]. {}"                                   -- [s.sort.rec]

/-! ### Application and operations -/

def Fid : Sig := .fct [] [("ρ", ["a"])] (opn [ia] "ρ") [] (opn [ia] "ρ")
#guard render (apply {} Fid (rec [ia, ib])) == "{a : [int], b : [int]}"     -- [app.ok]
#guard render (apply {} (.fct [] [] (rec []) ["b"] (rec [])) (rec [])) ==
  "error: generative result ∃[b]: use `applyEx`"                             -- [app.gen]
def Fgen : Sig := .fct ["a"] [] (rec [typ "t" (V "a")]) ["b"]
  (rec [typ "u" (V "b"), val "f" (V "a" ⇒ V "b")])
#guard renderEx (applyEx {} Fgen (rec [typ "t" int])) ==
  "∃[b]. {f : [int → b], u : [= b]}"                                         -- [appx.gen]
-- the result's ∃ is renamed apart from Γ's rigid `b`
#guard renderEx (applyEx { tvars := ["b"] } Fgen (rec [typ "t" (V "b")])) ==
  "∃[b']. {f : [b → b'], u : [= b']}"                                        -- [appx.fresh]
-- the functor's ∀ binder `a` vs a variable `a` in the argument
#guard renderEx (applyEx { tvars := ["a"] } (.fct ["a"] [] (rec [typ "t" (V "a")]) []
  (rec [val "x" (V "a")])) (rec [typ "t" (V "a")])) == "∃[]. {x : [a]}"      -- [appx.capture.arg]
#guard renderEx (applyEx {} (rec []) (rec [])) == "error: not a functor"     -- [renderx.err]
#guard renderEx (applyEx {} Fid (rec [ia])) == "∃[]. {a : [int]}"            -- [renderx.ok]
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

/-! ### diff, override, with (P2.5) -/

#guard render (diff (rec [ia, ib]) (rec [ib, ic])) == "{a : [int]}"          -- [diff.closed]
#guard render (diff (opn [ia, ib] "ρ") (rec [ib])) == "{a : [int], ..ρ}"     -- [diff.keep.tail]
#guard render (diff (opn [ia, ib] "ρ") (opn [ib] "ρ")) == "{a : [int]}"      -- [diff.same.tail]
#guard render (diff (opn [ia, ib] "ρ") (opn [ib] "σ")) ==
  "error: cannot remove the unknown labels of `..σ`"                         -- [diff.other.tail]
-- Spec question: `{a, b} \\ {b, ..σ}` with σ # {a} could be `{a}` (nothing left can be in σ);
-- the spec (§5.1) rejects it. Recorded in docs/prototype-plan.md.
#guard render (diff (rec [ia, ib]) (opn [ib] "σ")) ==
  "error: cannot remove the unknown labels of `..σ`"                         -- [diff.left.closed]
#guard render (diff (.val int) (rec [])) == "error: not a structure"         -- [diff.notrec]

#guard render (override {} (rec [ia, ib]) (rec [val "b" bool, ic])) ==
  "{a : [int], b : [int], c : [int]}"                                        -- [ov.closed]
-- left-biased: the left `b` wins
#guard render (override {} (rec [val "b" bool]) (rec [ib])) == "{b : [bool]}"  -- [ov.bias]
def Γo : Ctx := { rows := [("ρ", ["a", "b", "c"]), ("σ", ["a"])] }
#guard render (override Γo (opn [ia] "ρ") (rec [ia, ic])) == "{a : [int], c : [int], ..ρ}"  -- [ov.left.ok]
#guard render (override Γo (opn [ia] "σ") (rec [ic])) ==
  "error: `σ` is not known to lack [c]"                                      -- [ov.left.no]
-- the right tail must lack the left's labels: one of them might hide in it
#guard render (override Γo (rec [ia]) (opn [ib] "ρ")) == "{a : [int], b : [int], ..ρ}"  -- [ov.right.ok]
#guard render (override Γo (rec [ia, ic]) (opn [] "σ")) ==
  "error: `σ` is not known to lack [a, c]"                                   -- [ov.right.no]
#guard render (override Γo (opn [] "ρ") (opn [] "σ")) == "error: two tails (D4)"  -- [ov.two]

#guard render (withS {} (rec [ia, ib]) (rec [ic])) == "{a : [int], b : [int], c : [int]}"  -- [with.closed]
#guard render (withS {} (rec [ia, ib]) (rec [val "a" bool])) == "{a : [bool], b : [int]}"  -- [with.override]
#guard render (withS Γo (opn [ia] "ρ") (rec [ic])) == "{a : [int], c : [int], ..ρ}"  -- [with.add.ok]
#guard render (withS Γo (opn [ia] "σ") (rec [ic])) ==
  "error: `σ` is not known to lack [c]"                                      -- [with.add.no]
-- overriding a named component needs no lacks: it is not in the tail
#guard render (withS Γo (opn [ia] "σ") (rec [val "a" bool])) == "{a : [bool], ..σ}"  -- [with.override.open]
#guard render (withS Γo (rec [ia]) (opn [] "ρ")) ==
  "error: the declarations of `with` have no tail"                           -- [with.tail]
/-! ### Normal form (P2.6) -/

def labelsOf : Sig → List String
  | .str fs _ => fs.map (·.1)
  | _ => []

#guard (match (Sig.str [ib] (.str [ia] (.rvar "ρ"))).flatten with
  | .str [("a", _), ("b", _)] (.rvar "ρ") => true | _ => false)              -- [flatten.str]
#guard labelsOf (rec [ia, ia]).flatten == ["a", "a"]                         -- [flatten.err]
#guard (match (Sig.fct [] [] (.str [] (.str [ia] .nil)) [] (rec [])).flatten with
  | .fct _ _ (.str [_] .nil) _ _ => true | _ => false)                       -- [flatten.fct]
#guard ((Sig.val int).flatten).toStr == "[int]"                              -- [flatten.other]

#guard (opn [] "ρ").occ "ρ" true == [true]                                   -- [occ.tail]
#guard (opn [] "σ").occ "ρ" true == []                                       -- [occ.other]
#guard (rec [("A", opn [] "ρ")]).occ "ρ" false == [false]                    -- [occ.field]
#guard (Sig.fct [] [] (opn [] "ρ") [] (opn [] "ρ")).occ "ρ" true == [false, true]  -- [occ.dom.flip]
#guard (Sig.fct [] [("ρ", [])] (opn [] "ρ") [] (rec [])).occ "ρ" true == []  -- [occ.shadow]
#guard (Sig.val int).occ "ρ" true == []                                      -- [occ.comp]

#guard (Sig.typ (V "a")).rootTypes == ["a"]                                  -- [rt.typ]
#guard (rec [typ "t" (V "a"), ("A", rec [typ "u" (V "b")])]).rootTypes == ["a", "b"]  -- [rt.str]
#guard (Sig.val (V "a")).rootTypes == []                                     -- [rt.other]
#guard (opn [] "ρ").rootRows == ["ρ"]                                        -- [rr.tail]
#guard (rec []).rootRows == []                                               -- [rr.closed]
#guard (opn [("A", opn [] "σ")] "ρ").rootRows == ["ρ", "σ"]                  -- [rr.nested]
#guard (Sig.fct [] [] (opn [] "ρ") [] (rec [])).rootRows == []               -- [rr.other]

#guard inertRow "ρ" (opn [ia] "ρ") (rec [])                                  -- [inert.yes]
#guard !inertRow "ρ" (rec [("G", .fct [] [] (opn [] "ρ") [] (rec []))]) (rec [])  -- [inert.dom.neg]
#guard !inertRow "ρ" (opn [ia] "ρ") (opn [] "ρ")                             -- [inert.cod.pos]

def Finert : Sig := .fct [] [("ρ", ["a"])] (opn [ia] "ρ") [] (rec [ib])
def Fclosed : Sig := .fct [] [] (rec [ia]) [] (rec [ib])
def Fneg : Sig := .fct [] [("ρ", ["a"])] (opn [ia] "ρ") []
  (rec [("G", .fct [] [] (opn [] "ρ") [] (rec []))])
def FnegClosed : Sig := .fct [] [] (rec [ia]) [] (rec [("G", .fct [] [] (rec []) [] (rec []))])
def Fpoly : Sig := .fct [] [("ρ", ["a"])] (opn [ia] "ρ") [] (opn [] "ρ")
def Fpoly' : Sig := .fct [] [] (rec [ia]) [] (rec [])
def Fdn : Sig := .fct [] [("ρ", ["G", "a"])]
  (.str [ia, ("G", .fct [] [] (opn [] "ρ") [] (rec []))] (.rvar "ρ")) [] (rec [])
def Fgc : Sig := .fct ["a", "z"] [] (rec [typ "t" (V "a")]) [] (rec [])
def Fgcb : Sig := .fct [] [] (rec []) ["b", "y"] (rec [typ "u" (V "b")])
def Ford : Sig := .fct ["b", "a"] [] (rec [typ "t" (V "a"), typ "u" (V "b")]) []
  (rec [val "x" (V "b" ⇒ V "a")])
def Funr : Sig := .fct ["c", "b", "a"] [] (rec [val "x" (V "c"), typ "t" (V "a")]) []
  (rec [val "y" (V "b")])
def Frows : Sig := .fct [] [("σ", []), ("ρ", [])] (rec [("B", opn [] "σ"), ("A", opn [] "ρ")]) []
  (rec [("A", opn [] "ρ"), ("B", opn [] "σ")])
def Fcon : Sig := .fct [] [("ρ", ["b", "a", "a"])] (opn [ia] "ρ") [] (opn [] "ρ")
def Fdepth : Sig := .fct ["a"] [] (rec [typ "t" (V "a")]) []
  (rec [("G", .fct ["b"] [] (rec [typ "u" (V "b")]) [] (rec [val "x" (V "a" ⇒ V "b")]))])

#guard Finert.nf.toStr == "∀[]. {a : [int]} → ∃[]. {b : [int]}"             -- [nf.collapse.dom]
#guard Fneg.nf.toStr == "∀[]. {a : [int]} → ∃[]. {G : ∀[]. {} → ∃[]. {}}"   -- [nf.collapse.codneg]
#guard Fpoly.nf.toStr == "∀[ρ0#[a]]. {a : [int], ..ρ0} → ∃[]. {..ρ0}"       -- [nf.keep.poly]
#guard Fdn.nf.toStr ==
  "∀[ρ0#[G, a]]. {G : ∀[]. {..ρ0} → ∃[]. {}, a : [int], ..ρ0} → ∃[]. {}"    -- [nf.keep.domneg]
#guard Fgc.nf.toStr == "∀[α0]. {t : [= α0]} → ∃[]. {}"                      -- [nf.gc.as]
#guard Fgcb.nf.toStr == "∀[]. {} → ∃[α0]. {u : [= α0]}"                     -- [nf.gc.bs]
#guard Ford.nf.toStr ==
  "∀[α0, α1]. {t : [= α0], u : [= α1]} → ∃[]. {x : [α1 → α0]}"               -- [nf.order.as]
#guard Funr.nf.toStr ==
  "∀[α0, α1, α2]. {t : [= α0], x : [α1]} → ∃[]. {y : [α2]}"                  -- [nf.order.unrooted]
#guard Frows.nf.toStr ==
  "∀[ρ0#[], ρ1#[]]. {A : {..ρ0}, B : {..ρ1}} → ∃[]. {A : {..ρ0}, B : {..ρ1}}"  -- [nf.order.rs]
#guard Fcon.nf.toStr == "∀[ρ0#[a, b]]. {a : [int], ..ρ0} → ∃[]. {..ρ0}"     -- [nf.constraint]
#guard (rec [("F", Finert)]).nf.toStr == "{F : ∀[]. {a : [int]} → ∃[]. {b : [int]}}"  -- [nf.inner]
#guard (Sig.val int).nf.toStr == "[int]"                                     -- [nf.nonfct]
#guard (Sig.fct ["x"] [("τ", ["a"])] (opn [typ "a" (V "x")] "τ") [] (opn [] "τ")).nf.toStr ==
  (Sig.fct ["y"] [("υ", ["a"])] (opn [typ "a" (V "y")] "υ") [] (opn [] "υ")).nf.toStr  -- [nf.canon]
#guard Fdepth.nf.toStr ==
  "∀[α0]. {t : [= α0]} → ∃[]. {G : ∀[α1]. {u : [= α1]} → ∃[]. {x : [α0 → α1]}}"  -- [nf.canon.depth]

def nfSamples : List Sig :=
  [Finert, Fclosed, Fneg, FnegClosed, Fpoly, Fpoly', Fdn, Fgc, Fgcb, Ford, Frows, Fcon, Fdepth,
   rec [("F", Finert)], .str [ib] (.str [ia] .nil)]
-- nf is equivalent to its input (both directions of subtyping) and idempotent
#guard nfSamples.all fun s => ok (sub {} s s.nf) && ok (sub {} s.nf s)       -- [nf.equiv]
#guard nfSamples.all fun s => s.nf.nf.toStr == s.nf.toStr                    -- [nf.idem]
-- N1: equivalent signatures have the same normal form ...
#guard ok (sub {} Finert Fclosed) && ok (sub {} Fclosed Finert) &&
  Finert.nf.toStr == Fclosed.nf.toStr                                        -- [n1.inert]
#guard ok (sub {} Fneg FnegClosed) && ok (sub {} FnegClosed Fneg) &&
  Fneg.nf.toStr == FnegClosed.nf.toStr                                       -- [n1.codneg]
-- ... and inequivalent ones do not
#guard !(ok (sub {} Fpoly' Fpoly)) && Fpoly.nf.toStr != Fpoly'.nf.toStr       -- [n1.notequiv]

-- ρ under a functor in the domain is observable: collapsing it would change the meaning
def FdnCollapsed : Sig := .fct [] [] (rec [ia, ("G", .fct [] [] (rec []) [] (rec []))]) [] (rec [])
#guard ok (sub {} Fdn FdnCollapsed) && !(ok (sub {} FdnCollapsed Fdn)) &&
  Fdn.nf.toStr != FdnCollapsed.nf.toStr                                      -- [n1.domneg]

/-! ### Abstract signatures (P2.7) -/

#guard (ASig.nf (["a", "z"], rec [typ "t" (V "a")])).toStr == "∃[β0]. {t : [= β0]}"  -- [nfa.gc]
#guard (ASig.nf (["b", "a"], rec [typ "u" (V "b"), typ "t" (V "a")])).toStr ==
  "∃[β0, β1]. {t : [= β0], u : [= β1]}"                                      -- [nfa.order]
#guard (ASig.nf (["x"], rec [typ "t" (V "x")])).toStr ==
  (ASig.nf (["y"], rec [typ "t" (V "y")])).toStr                             -- [nfa.canon]
#guard ok (subA {} (["a"], rec [typ "t" (V "a"), val "x" (V "a")]) (["b"], rec [typ "t" (V "b")]))  -- [suba.ok]
#guard err (subA {} ([], rec [typ "t" int]) (["b"], rec [typ "t" (V "b"), val "x" (V "b")])) ==
  "missing component `x`"                                                    -- [suba.no]
#guard err (subA {} (["a"], rec [typ "t" (V "a")]) ([], rec [typ "t" int])) ==
  "t: types differ: a vs int"                                                -- [suba.rigid]
-- the package's own `a` is not the outer `a`
#guard err (subA { tvars := ["a"] } (["a"], rec [typ "t" (V "a")]) ([], rec [typ "t" (V "a")])) ==
  "t: types differ: a' vs a"                                                 -- [suba.fresh]

/-! ### Unification and join (P2.7) -/

def showθ (r : Except String (List (String × Ty))) : String :=
  match r with
  | .ok θ => toString (θ.map fun (a, t) => s!"{a}:={t.toStr}")
  | .error e => s!"error: {e}"

#guard (V "a").res [("a", V "b"), ("b", int)] == int                        -- [res.chain]
#guard (V "c").res [("a", int)] == V "c"                                     -- [res.free]
#guard (V "a" ⇒ V "b").res [("a", int)] == (int ⇒ V "b")                    -- [res.arr]

#guard showθ (unify ["a"] [] "p" (V "a") (V "a")) == "[]"                    -- [unify.same]
#guard showθ (unify ["a"] [] "p" (V "a") (V "c")) == "[a:=c]"                -- [unify.vv.l]
#guard showθ (unify ["b"] [] "p" (V "c") (V "b")) == "[b:=c]"                -- [unify.vv.r]
#guard showθ (unify [] [] "p" (V "c") (V "d")) ==
  "error: `p` is `c` in one signature and `d` in the other"                  -- [unify.vv.rigid]
#guard showθ (unify ["a"] [] "p" (V "a") (int ⇒ int)) == "[a:=int → int]"   -- [unify.bind.l]
#guard showθ (unify ["b"] [] "p" int (V "b")) == "[b:=int]"                  -- [unify.bind.r]
#guard showθ (unify ["a"] [] "p" (V "a") (V "a" ⇒ int)) ==
  "error: `p`: `a` occurs in `a → int`"                                      -- [unify.occurs.l]
#guard showθ (unify ["b"] [] "p" (V "b" ⇒ int) (V "b")) ==
  "error: `p`: `b` occurs in `b → int`"                                      -- [unify.occurs.r]
#guard showθ (unify [] [] "p" (V "c") int) ==
  "error: `p` is `c` in one signature and `int` in the other"                -- [unify.rigid.l]
#guard showθ (unify [] [] "p" int (V "c")) ==
  "error: `p` is `int` in one signature and `c` in the other"                -- [unify.rigid.r]
#guard showθ (unify [] [] "p" int int) == "[]"                               -- [unify.base]
#guard showθ (unify [] [] "p" int bool) ==
  "error: `p` is `int` in one signature and `bool` in the other"             -- [unify.base.clash]
#guard showθ (unify ["a", "b"] [] "p" (V "a" ⇒ int) (bool ⇒ V "b")) ==
  "[a:=bool, b:=int]"                                                        -- [unify.arr]
#guard showθ (unify [] [] "p" (int ⇒ int) int) ==
  "error: `p` is `int → int` in one signature and `int` in the other"        -- [unify.shape]
#guard showθ (unify ["b"] [("a", V "b")] "p" (V "a") int) == "[a:=b, b:=int]"  -- [unify.res]

def j (Γ : Ctx) (a₁ a₂ : ASig) : String := renderA (join Γ a₁ a₂)
#guard j {} ([], rec [ia]) ([], rec [ib]) == "∃[]. {a : [int], b : [int]}"  -- [join.disjoint]
#guard j {} (["α"], rec [typ "t" (V "α"), val "x" (V "α")]) (["β"], rec [typ "t" (V "β"), val "y" (V "β")]) ==
  "∃[β0]. {t : [= β0], x : [β0], y : [β0]}"                                  -- [join.share]
#guard j {} (["α"], rec [typ "t" (V "α")]) ([], rec [typ "t" int]) == "∃[]. {t : [= int]}"  -- [join.manifest]
#guard j {} ([], rec [typ "t" int]) ([], rec [typ "t" bool]) ==
  "error: `t` is `int` in one signature and `bool` in the other"             -- [join.clash]
#guard j {} ([], rec [("A", rec [typ "t" int])]) ([], rec [("A", rec [typ "t" bool])]) ==
  "error: `A.t` is `int` in one signature and `bool` in the other"           -- [join.path]
#guard j {} (["α"], rec [typ "t" (V "α"), typ "u" (V "α")]) (["β"], rec [typ "t" (V "β"), typ "u" (V "β" ⇒ int)]) ==
  "error: `u`: `β` occurs in `β → int`"                                      -- [join.occurs]
#guard j {} ([], rec [ia]) ([], rec [typ "a" int]) == "error: component `a` has different sorts"  -- [join.sort]
#guard j {} ([], rec [("A", rec [val "x" int])]) ([], rec [("A", rec [val "y" int])]) ==
  "∃[]. {A : {x : [int], y : [int]}}"                                        -- [join.deep]
#guard j {} ([], rec [val "x" int]) ([], rec [val "x" bool]) ==
  "error: `x` is `int` in one signature and `bool` in the other"             -- [join.val]
#guard j { tvars := ["c"] } ([], rec [typ "t" (V "c")]) ([], rec [typ "t" int]) ==
  "error: `t` is `c` in one signature and `int` in the other"                -- [join.rigid]
#guard j {} ([], rec [("f", Fclosed)]) ([], rec [("f", Fclosed)]) ==
  "∃[]. {f : ∀[]. {a : [int]} → ∃[]. {b : [int]}}"                           -- [join.fct.ok]
-- Layer 1's counterexample: functor components are checked, not unified (J2)
#guard j {} (["α"], rec [("f", .fct [] [] (rec [val "x" (V "α")]) [] (rec [val "y" (V "α")]))])
  (["β"], rec [("f", .fct [] [] (rec [val "x" int]) [] (rec [val "y" (V "β")]))]) ==
  "error: functor components `f` differ"                                     -- [join.fct.nounify]
#guard j {} (["α"], rec [typ "t" (V "α"), ("f", .fct [] [] (rec [val "x" (V "α")]) [] (rec []))])
  ([], rec [typ "t" int, ("f", .fct [] [] (rec [val "x" int]) [] (rec []))]) ==
  "∃[]. {f : ∀[]. {x : [int]} → ∃[]. {}, t : [= int]}"                       -- [join.fct.theta]
-- the operands' prefixes are distinct even when their names coincide
#guard j {} (["α"], rec [typ "t" (V "α")]) (["α"], rec [typ "u" (V "α")]) ==
  "∃[β0, β1]. {t : [= β0], u : [= β1]}"                                      -- [join.rename]
#guard j {} ([], .val int) ([], .val int) == "error: join: not a structure"  -- [join.notrec]
#guard renderA (.error "x") == "error: x"                                   -- [rendera.err]

def Γj : Ctx := { rows := [("ρ", ["a", "b"]), ("σ", ["a", "b"]), ("τ", ["a"])] }
#guard j Γj ([], opn [ia] "ρ") ([], opn [ib] "ρ") == "∃[]. {a : [int], b : [int], ..ρ}"  -- [join.tail.same]
#guard renderA (.ok ([], rec [])) == "∃[]. {}"                               -- [rendera.ok]
#guard j Γj ([], opn [ia] "τ") ([], opn [ib] "τ") ==
  "error: `τ` is not known to lack [a, b]"                                   -- [join.tail.same.no]
#guard j Γj ([], opn [ia] "ρ") ([], rec [ib]) == "∃[]. {a : [int], b : [int], ..ρ}"  -- [join.tail.left]
#guard j Γj ([], opn [ia] "τ") ([], rec [ib]) == "error: `τ` is not known to lack [b]"  -- [join.tail.left.no]
#guard j Γj ([], rec [ib]) ([], opn [ia] "ρ") == "∃[]. {a : [int], b : [int], ..ρ}"  -- [join.tail.right]
#guard j Γj ([], rec [ib]) ([], opn [ia] "τ") == "error: `τ` is not known to lack [b]"  -- [join.tail.right.no]
#guard j Γj ([], opn [] "ρ") ([], opn [] "σ") ==
  "error: different row tails `..ρ` and `..σ`"                               -- [join.tail.diff]
#guard j Γj ([], rec [("A", opn [ia] "ρ")]) ([], rec [("A", rec [ib])]) ==
  "∃[]. {A : {a : [int], b : [int], ..ρ}}"                                   -- [join.tail.deep]

-- J1: every successful join above is below both operands
def joinSamples : List (Ctx × ASig × ASig) :=
  [({}, ([], rec [ia]), ([], rec [ib])),
   ({}, (["α"], rec [typ "t" (V "α"), val "x" (V "α")]), (["β"], rec [typ "t" (V "β"), val "y" (V "β")])),
   ({}, (["α"], rec [typ "t" (V "α")]), ([], rec [typ "t" int])),
   ({}, ([], rec [("A", rec [val "x" int])]), ([], rec [("A", rec [val "y" int])])),
   ({}, (["α"], rec [typ "t" (V "α"), ("f", .fct [] [] (rec [val "x" (V "α")]) [] (rec []))]),
        ([], rec [typ "t" int, ("f", .fct [] [] (rec [val "x" int]) [] (rec []))])),
   ({}, (["α"], rec [typ "t" (V "α")]), (["α"], rec [typ "u" (V "α")])),
   (Γj, ([], opn [ia] "ρ"), ([], opn [ib] "ρ")),
   (Γj, ([], opn [ia] "ρ"), ([], rec [ib])),
   (Γj, ([], rec [("A", opn [ia] "ρ")]), ([], rec [("A", rec [ib])]))]
#guard joinSamples.all fun (Γ, a₁, a₂) =>
  match join Γ a₁ a₂ with
  | .ok r => ok (subA Γ r a₁) && ok (subA Γ r a₂)
  | .error _ => false                                                        -- [join.j1]

/-! ### Option 1″ (D8): glb, lub, bounds -/

def Rl (ls : List String) : Sig := rec (ls.map fun l => (l, .val int))
def Pf (ls : List String) : Sig :=
  .fct ["α"] [] (rec [typ "t" (V "α")]) [] (rec (ls.map fun l => (l, .val (V "α"))))
def g (Γ : Ctx) (a b : Sig) : String := render (glbS Γ a b)
def lu (a b : Sig) : String := ((lubS a b).map Sig.toStr).getD "none"
def Γg : Ctx := { rows := [("ρ", ["a", "b"]), ("σ", ["a", "b"]), ("τ", ["a"])] }

#guard g {} (.val int) (.val int) == "[int]"                                 -- [glb.val.eq]
#guard g {} (.val int) (.val bool) == "error: no glb of [int] and [bool]"    -- [glb.val.ne]
#guard g {} (.typ int) (.typ int) == "[= int]"                               -- [glb.typ.eq]
#guard g {} (.typ int) (.typ bool) == "error: no glb of [= int] and [= bool]"  -- [glb.typ.ne]
-- monomorphic functors: lub of the domains, glb of the codomains
#guard g {} (fn (rec [ia]) (Rl ["x"])) (fn (rec [ib]) (Rl ["y"])) ==
  "∀[]. {} → ∃[]. {x : [int], y : [int]}"                                    -- [glb.fct.mono]
#guard g {} (Pf ["x"]) (Pf ["x"]) == (Pf ["x"]).toStr                        -- [glb.fct.poly.eq]
#guard g {} (Pf ["x"]) (Pf ["y"]) == "error: no glb of polymorphic functors"  -- [glb.fct.poly.ne]
#guard g {} (rec [ia]) (rec [ib]) == "{a : [int], b : [int]}"                -- [glb.str.union]
#guard g {} (rec [("A", rec [ia])]) (rec [("A", rec [ib])]) == "{A : {a : [int], b : [int]}}"  -- [glb.str.common]
#guard g Γg (opn [ia] "ρ") (opn [ib] "ρ") == "{a : [int], b : [int], ..ρ}"   -- [glb.str.tail.same]
#guard g Γg (opn [] "ρ") (opn [] "σ") == "error: no glb: tails"              -- [glb.str.tail.ne]
#guard g Γg (opn [ia] "ρ") (rec [ib]) == "{a : [int], b : [int], ..ρ}"       -- [glb.str.tail.left]
#guard g Γg (opn [ia] "τ") (rec [ib]) == "error: no glb: tail"               -- [glb.str.tail.left.no]
#guard g Γg (rec [ib]) (opn [ia] "ρ") == "{a : [int], b : [int], ..ρ}"       -- [glb.str.tail.right]
#guard g Γg (rec [ib]) (opn [ia] "τ") == "error: no glb: tail"               -- [glb.str.tail.right.no]
#guard g {} (.val int) (.typ int) == "error: no glb: different sorts"        -- [glb.sort]
#guard g {} (rec [ia, ia]) (rec []) == "error: duplicate label `a`"          -- [glb.dup]

#guard lu (.val int) (.val int) == "[int]"                                   -- [lub.val.eq]
#guard lu (.val int) (.val bool) == "none"                                   -- [lub.val.ne]
#guard lu (.typ int) (.typ int) == "[= int]"                                 -- [lub.typ.eq]
#guard lu (.typ int) (.typ bool) == "none"                                   -- [lub.typ.ne]
#guard lu (fn (rec [ia]) (Rl ["x", "y"])) (fn (rec [ib]) (Rl ["x", "z"])) ==
  "∀[]. {a : [int], b : [int]} → ∃[]. {x : [int]}"                           -- [lub.fct.mono]
#guard lu (fn (rec [ia]) (rec [])) (fn (rec [val "a" bool]) (rec [])) == "none"  -- [lub.fct.nodomglb]
#guard lu (Pf ["x"]) (Pf ["x"]) == (Pf ["x"]).toStr                          -- [lub.fct.poly.eq]
#guard lu (Pf ["x"]) (Pf ["y"]) == "none"                                    -- [lub.fct.poly.ne]
-- shared labels whose components have a lub; `a` differs and is dropped
#guard lu (rec [val "a" int, ib, ic]) (rec [val "a" bool, ib]) == "{b : [int]}"  -- [lub.str]
#guard lu (opn [ia] "ρ") (opn [ia] "ρ") == "{a : [int], ..ρ}"                -- [lub.str.tail.same]
#guard lu (opn [ia] "ρ") (rec [ia]) == "{a : [int]}"                         -- [lub.str.tail.diff]
#guard lu (.val int) (.typ int) == "none"                                    -- [lub.sort]
#guard lu (rec [ia, ia]) (rec []) == "none"                                  -- [lub.dup]

#guard render (glb {} []) == "error: glb of nothing"                         -- [glbl.nil]
#guard render (glb {} [rec [ia]]) == "{a : [int]}"                           -- [glbl.one]
#guard render (glb {} [rec [ia], rec [ib], rec [ic]]) == "{a : [int], b : [int], c : [int]}"  -- [glbl.many]

def showCol (r : List (String × String × Sig) × List (String × String)) : String :=
  s!"{r.1.map fun (ρ, l, u) => s!"{ρ}.{l}≤{u.toStr}"} {r.2.map fun (ρ, π) => s!"{ρ}~{π}"}"
#guard showCol (collect ["ρ"] (opn [ia] "ρ") (rec [ia, ib])) == "[ρ.b≤[int]] []"  -- [col.left]
#guard showCol (collect ["ρ"] (opn [] "ρ") (opn [ib] "π")) == "[ρ.b≤[int]] [ρ~π]"  -- [col.tail]
#guard showCol (collect ["ρ"] (opn [] "ρ") (opn [] "ρ")) == "[] []"          -- [col.tail.same]
-- a flexible row on the right gives no upper bound (the minimal choice is verified later)
#guard showCol (collect ["ρ"] (rec [ia, ib]) (opn [ia] "ρ")) == "[] []"      -- [col.right]
#guard showCol (collect ["ρ"] (opn [] "σ") (rec [ib])) == "[] []"            -- [col.rigid]
-- functor domains swap sides
#guard showCol (collect ["ρ"] (fn (rec [ib]) (rec [])) (fn (opn [] "ρ") (rec []))) ==
  "[ρ.b≤[int]] []"                                                           -- [col.fct.swap]
#guard showCol (collect ["ρ"] (rec [("A", opn [] "ρ")]) (rec [("A", rec [ib])])) ==
  "[ρ.b≤[int]] []"                                                           -- [col.common]
#guard showCol (collect ["ρ"] (.val int) (.val int)) == "[] []"              -- [col.other]
#guard showCol (collect ["ρ"] (rec [ia, ia]) (rec [])) == "[] []"            -- [col.dup]

#guard render (solveRow {} "ρ" [] []) == "{}"                                -- [solve.none]
#guard render (solveRow {} "ρ" [("ρ", "b", Rl ["x"]), ("ρ", "b", Rl ["y"]), ("σ", "c", Rl [])] []) ==
  "{b : {x : [int], y : [int]}}"                                             -- [solve.labels]
#guard render (solveRow {} "ρ" [] [("ρ", "π")]) == "{..π}"                   -- [solve.tail]
#guard render (solveRow {} "ρ" [] [("ρ", "π"), ("ρ", "κ")]) ==
  "error: `ρ` would need two tails [π, κ]"                                   -- [solve.twotails]
#guard render (solveRow {} "ρ" [("ρ", "b", .val int), ("ρ", "b", .val bool)] []) ==
  "error: no glb of [int] and [bool]"                                        -- [solve.noglb]

-- option 1″ finds `b : {y, z}`, the glb of two upper bounds, which options 1 and 1′ cannot
def F3 (L : List String) (dom x1 x2 h : Fields) : Sig :=
  .fct [] [("π", L)] (opn (ia :: dom) "π") []
    (rec [("X1", opn x1 "π"), ("X2", opn x2 "π"), ("H", .fct [] [] (opn h "π") [] (rec []))])
def Ga := F3 ["a"] [] [] [] []
def Gc := F3 ["a", "b"] [("b", Rl ["y", "z", "w"])] [("b", Rl ["y"])] [("b", Rl ["z"])] [("b", Rl ["y", "z", "v"])]
#guard !(ok (sub { fctSearch := 2 } Ga Gc)) && ok (sub { fctSearch := 3 } Ga Gc)  -- [s.search.level3]
-- when the computed witness fails, the exact remainder's error is reported
#guard err (sub { fctSearch := 3 } Fwide (.fct [] [("π", ["a"])] (opn [ia] "π") [] (opn [] "π"))) ==
  "`π` is not known to lack [a, b]"                                          -- [s.search.level3.fail]

end RowModules.ProtoRows.Coverage
