(*
 * (c) 2014 Andreas Rossberg
 * Modified: rows; see rows/NOTES.md
 *)

open Types
open Env
open Erase


(* Errors *)

type error =
  | Missing
  | Extra
  | MustLack
  | RowInRow
  | Mismatch of typ * typ
  | Struct of lab * error
  | FunEffect of eff * eff
  | FunParam of error
  | FunResult of error
  | Type of error
  | Wrap of error
  | Left of error
  | Right of error

exception Sub of error

let quote x = "`" ^ x ^ "'"

let rec string_of_error = function
  | Missing -> "missing"
  | Extra -> "may only be dropped where a type is written, and not from what a function takes"
  | MustLack -> "must not be there, since it is added later"
  | RowInRow -> "has a rest of its own, so it cannot be part of a rest"
  | Mismatch(t1, t2) ->
    "mismatch (" ^ string_of_typ_sort t1 ^ " vs " ^ string_of_typ_sort t2 ^ ")"
    ^ " (trying " ^ string_of_typ t1 ^ " < " ^ string_of_typ t2 ^ ")"
  | Struct(l, e) -> "field " ^ quote l ^ ": " ^ string_of_error e
  | FunEffect(p1, p2) -> "mismatch (" ^
    string_of_eff_sort p1 ^ " vs " ^ string_of_eff_sort p2 ^ " function)"
  | FunParam e -> "function parameter type: " ^ string_of_error e
  | FunResult e -> "function result type: " ^ string_of_error e
  | Type e -> "type" ^ string_of_error e
  | Wrap e -> "wrapped" ^ string_of_error e
  | Left e -> ": " ^ string_of_error e
  | Right e -> " on right-hand side: " ^ string_of_error e


(* Materialization *)

let rec materialize_typ = function
  | StrT(r) -> IL.TupE(map_row materialize_typ r)
  | TypT(s) -> IL.LamE("_", erase_extyp s, IL.TupE[])
  | RecT(ak, t) as t' ->
    IL.instE(IL.genE(erase_bind [ak], materialize_typ t), [erase_typ t'])
  | FunT(aks, t1, ExT([], t2), Explicit Pure) ->
    IL.genE(erase_bind aks, IL.LamE("_", erase_typ t1, materialize_typ t2))
  | _ -> assert false


(* Lifting *)

let lift env zs =
  let dom = domain_typ env in
  List.filter (fun z ->
    match !z with
    | Det _ -> false
    | Undet u -> u.vars <- VarSet.inter u.vars dom; true
  ) zs


module IdSet = Set.Make(struct type t = int let compare = compare end)
let warned_already = ref IdSet.empty

let lift_warn at t env zs =
  let dom = domain_typ env in
  List.filter (fun z ->
    match !z with
    | Det _ -> false
    | Undet u ->
      let local = VarSet.diff u.vars dom in
      if not (VarSet.is_empty local) then (
        u.vars <- VarSet.inter u.vars dom;
        if not (IdSet.mem u.id !warned_already) && occurs_typ u t then (
          let names = String.concat ", " (VarSet.elements local) in
          Source.warn at (
            "undetermined type " ^ string_of_typ (InferT z) ^
            " local to type " ^ names ^ " in type " ^ string_of_typ t
          )
        );
        warned_already := IdSet.add u.id !warned_already
      );
      true
  ) zs


(* Subtyping *)

let resolve_typ z t =
  Trace.sub (lazy ("[resolve_typ] z = " ^ string_of_norm_typ (InferT(z))));
  Trace.sub (lazy ("[resolve_typ] t = " ^ string_of_norm_typ t));
  resolve_typ z t

let unify_typ t1 t2 =
  Trace.sub (lazy ("[unify_typ] t1 = " ^ string_of_norm_typ t1));
  Trace.sub (lazy ("[unify_typ] t2 = " ^ string_of_norm_typ t2));
  unify_typ t1 t2


(* Strict: no field may be dropped, since the expected type was inferred or is
   the parameter of a small function. *)
let exact = ref false
let with_exact b f =
  let old = !exact in
  exact := old || b;
  match f () with
  | x -> exact := old; x
  | exception e -> exact := old; raise e

let rec sub_typ env t1 t2 ps =
  with_exact (!strict_flag && is_inferred t2) (fun () -> sub_typ' env t1 t2 ps)

and sub_typ' env t1 t2 ps =
  Trace.sub (lazy ("[sub_typ] t1 = " ^ string_of_norm_typ t1));
  Trace.sub (lazy ("[sub_typ] t2 = " ^ string_of_norm_typ t2));
  Trace.sub (lazy ("[sub_typ] ps = " ^
    String.concat ", " (List.map string_of_norm_typ ps)));
  let e1 = IL.VarE("x") in
  let ts, zs, e =
    match norm_typ t1,
      freshen_typ env (if !strict_flag then head_typ t2 else norm_typ t2) with
    | t1, FunT(aks21, t21, ExT(aks22, t22), Implicit) ->
      assert (aks22 = []);
      let ts, zs, f = sub_typ (add_typs aks21 env) t1 t22 ps in
      List.map (fun t -> lamT(type_binds aks21, t)) ts, lift env zs,
      IL.genE(erase_bind aks21, (IL.LamE("y", erase_typ t21, IL.AppE(f, e1))))

    | FunT(aks11, t11, ExT(aks12, t12), Implicit), t2 ->
      assert (aks12 = []);
      (* The parameters of an expected function are in scope for the instance. *)
      let aks2 = match t2 with FunT(aks2, _, _, Explicit _) -> aks2 | _ -> [] in
      let ts1, zs1 = guess_typs (Env.domain_typ (add_typs aks2 env)) aks11 in
      let t1' = subst_typ (subst aks11 ts1) t12 in
      let ts2, zs2, f = sub_typ env t1' t2 ps in
      let e = IL.AppE(f, IL.AppE(IL.instE(e1, List.map erase_typ ts1),
        materialize_typ (subst_typ (subst aks11 ts1) t11))) in
      (match t2 with
      | FunT(_, t21, _, _) when aks2 <> [] ->
        ts2, lift env (zs1 @ zs2),
        IL.genE(erase_bind aks2, IL.LamE("y", erase_typ t21,
          IL.AppE(IL.instE(e, List.map erase_typ (varTs aks2)), IL.VarE("y"))))
      | _ -> ts2, zs1 @ zs2, e)

    | TypT(s1), TypT(s2) ->
      (match s1, s2, ps with
      | ExT(aks1, t), ExT([], p1), p2::ps' when p1 = p2 ->
        if aks1 <> [] || 
          not (!undecidable_flag || is_small_typ t && not (has_open_rest t)) then
          raise (Sub (Mismatch (t1, t2)));
        [t], [], e1
      | _ ->
        let zs = try equal_extyp env s1 s2 with Sub e -> raise (Sub (Type e)) in
        [], zs, e1
      )

    | StrT(tr1), StrT(tr2) ->
      sub_str env tr1 tr2 ps e1

    | FunT(aks1, t11, s1, Explicit p1), FunT(aks2, t21, s2, Explicit p2) ->
      if p1 = Impure && p2 = Pure then raise (Sub (FunEffect(p1, p2)));
      let env' = add_typs aks2 env in
      let ts1, zs1, f1 =
        try with_exact (!strict_flag && is_small_typ t1) (fun () ->
          sub_typ env' t21 t11 (varTs aks1)) with Sub e ->
          raise (Sub (FunParam e)) in
      let ps' = List.map (fun p -> appT(p, varTs (type_binds aks2))) ps in
      let ts2, zs2, f2 =
        try sub_extyp env' (subst_extyp (subst aks1 ts1) s1) s2 ps'
        with Sub e -> raise (Sub (FunResult e)) in
      List.map (fun t -> lamT(type_binds aks2, t)) ts2, lift env (zs1 @ zs2),
      IL.genE(erase_bind aks2, (IL.LamE("y", erase_typ t21,
        IL.AppE(f2, IL.AppE(IL.instE(e1, List.map erase_typ ts1),
          IL.AppE(f1, IL.VarE("y")))))))

    | WrapT(s1), WrapT(s2) ->
      let _, zs, f =
        try sub_extyp env s1 s2 [] with Sub e -> raise (Sub (Wrap e)) in
      [], zs, IL.TupE["wrap", IL.AppE(f, IL.DotE(e1, "wrap"))]

    | AppT(t1', ts1), AppT(t2', ts2) ->
      (try
        let zs1 = equal_typ env t1' t2' in
        let zs2 = List.concat (List.map2 (equal_typ env) ts1 ts2) in
        [], zs1 @ zs2, e1
      with Sub e ->
        raise (Sub (Mismatch(t1, t2)))
      )

    | DotT(t1', l1), DotT(t2', l2) ->
      if l1 <> l2 then raise (Sub (Mismatch(t1, t2))) else
      let zs = try equal_typ env t1' t2' with Sub e ->
        raise (Sub (Mismatch(t1, t2))) in
      [], zs, e1

    | RecT(ak1, t1'), RecT(ak2, t2') ->
      if snd ak1 <> snd ak2 then
        raise (Sub (Mismatch(t1, t2)));
      let zs = try
          equal_typ (add_typs [ak2] env)
            (subst_typ (subst [ak1] (varTs [ak2])) t1') t2'
        with Sub e ->
          raise (Sub (Mismatch(t1, t2)))
      in [], lift env zs, e1

    | InferT(z) as t1, (TypT(_) as t2) ->
      let t11, zs1 = guess_typ (Env.domain_typ env) BaseK in
      let t1' = TypT(ExT([], t11)) in
      let ts, zs2, f = sub_typ env t1' t2 ps in
      if not (resolve_typ z t1') then raise (Sub (Mismatch(t1, t2)));
      ts, zs1 @ zs2, IL.AppE(f, e1)

    | InferT(z) as t1, (StrT(tr2) as t2) ->
      let tzsr = guess_row env tr2 true in
      let t1' = StrT(map_row fst tzsr) in
      let zs1 = List.concat (List.map snd (List.map snd tzsr)) in
      let ts, zs2, f = sub_typ env t1' t2 ps in
      if not (resolve_typ z t1') then raise (Sub (Mismatch(t1, t2)));
      ts, zs1 @ zs2, IL.AppE(f, e1)

    | InferT(z) as t1, (FunT([], t21, ExT([], t22), Explicit Impure) as t2) ->
      let t11, zs1 = guess_typ (Env.domain_typ env) BaseK in
      let t12, zs2 = guess_typ (Env.domain_typ env) BaseK in
      let t1' = FunT([], t11, ExT([], t12), Explicit Impure) in
      let ts, zs3, f = sub_typ env t1' t2 ps in
      if not (resolve_typ z t1') then raise (Sub (Mismatch(t1, t2)));
      ts, zs1 @ zs2 @ zs3, IL.AppE(f, e1)

    | InferT(z) as t1, t2 ->
      if not (resolve_typ z t2) then raise (Sub (Mismatch(t1, t2)));
      [], [], e1

    | TypT(_) as t1, (InferT(z) as t2) ->
      let t21, zs1 = guess_typ (Env.domain_typ env) BaseK in
      let t2' = TypT(ExT([], t21)) in
      let ts, zs2, f = sub_typ env t1 t2' ps in
      if not (resolve_typ z t2') then raise (Sub (Mismatch(t1, t2)));
      ts, zs1 @ zs2, IL.AppE(f, e1)

    | StrT(tr1) as t1, (InferT(z) as t2) ->
      let tzsr = guess_row env tr1 (snd (split_row tr1) <> None) in
      let t2' = StrT(map_row fst tzsr) in
      let zs1 = List.concat (List.map snd (List.map snd tzsr)) in
      let ts, zs2, f = sub_typ env t1 t2' ps in
      if not (resolve_typ z t2') then raise (Sub (Mismatch(t1, t2)));
      ts, zs1 @ zs2, IL.AppE(f, e1)

    | FunT([], t11, ExT([], t12), Explicit p) as t1, (InferT(z) as t2) ->
      let t21, zs1 = guess_typ (Env.domain_typ env) BaseK in
      let t22, zs2 = guess_typ (Env.domain_typ env) BaseK in
      let t2' = FunT([], t21, ExT([], t22), Explicit Impure) in
      let ts, zs3, f = sub_typ env t1 t2' ps in
      if not (resolve_typ z t2') then raise (Sub (Mismatch(t1, t2)));
      ts, zs1 @ zs2 @ zs3, IL.AppE(f, e1)

    | t1, (InferT(z) as t2) ->
      if not (resolve_typ z t1) then raise (Sub (Mismatch(t1, t2)));
      [], [], e1

    | t1', t2' when unify_typ t1' t2' ->
      [], [], e1

    | _ -> raise (Sub (Mismatch(t1, t2)))
  in
  Trace.sub (lazy ("[sub_typ] done t1 = " ^ string_of_norm_typ t1));
  Trace.sub (lazy ("[sub_typ] done t2 = " ^ string_of_norm_typ t2));
  Trace.sub (lazy ("[sub_typ] done ts = " ^
    String.concat ", " (List.map string_of_norm_typ ts)));
  Trace.sub (lazy ("[sub_typ] done x -> " ^ IL.string_of_exp e));
  ts, zs, IL.LamE("x", erase_typ t1, e)

and sub_extyp env s1 s2 ps =
  Trace.sub (lazy ("[sub_extyp] s1 = " ^ string_of_norm_extyp s1));
  Trace.sub (lazy ("[sub_extyp] s2 = " ^ string_of_norm_extyp s2));
  let ExT(aks2, t2) = freshen_extyp env s2 in
  let ExT(aks1, t1) = freshen_extyp (add_typs aks2 env) s1 in
  match aks1, aks2 with
  | [], [] ->
    sub_typ env t1 t2 ps
  | _ ->
    let ts, zs, f = sub_typ (add_typs aks1 env) t1 t2 (varTs aks2) in
    [], lift env zs,
    IL.LamE("x", erase_extyp s1,
      IL.openE(IL.VarE("x"), List.map fst aks1, "y",
        IL.packE(List.map erase_typ ts,
          IL.AppE(f, IL.VarE("y")), erase_extyp s2)))

(* A record type of unknown field types with the labels of tr, open or closed. *)
and guess_row env tr is_open =
  let vars = Env.domain_typ env in
  let r = known_row tr in
  map_row (fun _ -> guess_typ vars BaseK) r @
  (if is_open then
    [tail_lab, guess_typ vars (RowK(List.sort compare (List.map fst r)))]
  else [])

(* Records with tails. Fields missing on the left extend its unknown rest. The
   tail on the right is solved with exactly the fields left over, except those
   it must not contain, which are dropped as by width subtyping. *)
and sub_str env tr1 tr2 ps e1 =
  let r1, tl1 = split_row tr1 in
  let r2, tl2 = split_row tr2 in
  let missing = List.map fst (diff_row r2 r1) in
  let r1, tl1, zs0 =
    match missing, tl1 with
    | [], _ | _, None -> r1, tl1, []
    | _, Some t ->
      match extend_tail t missing with
      | Some (r, t', zs) -> r1 @ r, Some t', zs
      | None -> raise (Sub (Struct(List.hd missing, Missing)))
  in
  let ts, zs, fs = sub_row env r1 r2 ps in
  let er = List.map2 (fun (l, _) f -> l, IL.AppE(f, IL.DotE(e1, l))) r2 fs in
  let clash ls r =
    if !strict_flag then
      List.iter (fun (l, _) ->
        if List.mem l ls && not (List.mem_assoc l r2) then
          raise (Sub (Struct(l, MustLack)))) r in
  match tl2 with
  | None when !exact || !strict_flag && List.exists is_tail tr2 ->
    (match diff_row r1 r2 with
    | (l, _)::_ -> raise (Sub (Struct(l, Extra)))
    | [] -> ());
    (match tl1 with
    | None -> ()
    | Some t ->
      match norm_typ t with
      | InferT(z) when resolve_typ z (StrT[]) -> ()
      | _ -> raise (Sub (Mismatch(StrT tr1, StrT tr2))));
    ts, zs0 @ zs, IL.TupE(er)
  | None -> ts, zs0 @ zs, IL.TupE(er)
  | Some t2 ->
    let t2 = norm_typ t2 in
    let same =
      match (match tl1 with Some t -> Some (norm_typ t) | None -> None), t2 with
      | Some (InferT(z1)), InferT(z2) -> z1 == z2
      | Some (InferT _), _ | _, InferT _ | None, _ -> false
      | Some t1, _ -> t1 = t2 in
    match t2, Lib.List.drop (List.length ts) ps with
    | t2, p::_ when t2 = p ->
      (* An abstract rest: exactly the fields left over, small or large. *)
      let ls = match kind_of_typ t2 with RowK(ls) -> ls | _ -> assert false in
      clash ls r1;
      let rest = List.filter (fun (l, _) -> not (List.mem l ls)) r1 in
      List.iter (fun (l, t) ->
        if not !undecidable_flag && binds_row_typ t then
          raise (Sub (Struct(l, RowInRow)))) rest;
      (match tl1 with
      | Some t1 when not (lack ls t1) ->
        raise (Sub (Mismatch(StrT tr1, StrT tr2)))
      | _ -> ());
      let er' = er @ List.map (fun (l, _) -> l, IL.DotE(e1, l)) rest in
      ts @ [StrT(join_row rest tl1)], zs0 @ zs,
      if tl1 = None then IL.TupE(er') else IL.ExtE(e1, List.map fst r1, er')
    | InferT(z2), _ when not same ->
      let ls = match kind_of_typ t2 with RowK(ls) -> ls | _ -> assert false in
      clash ls r1;
      let rest = List.filter (fun (l, _) -> not (List.mem l ls)) r1 in
      let subs = List.map (fun (l, t) ->
          let t', zs1 = guess_typ (Env.domain_typ env) BaseK in
          let _, zs2, f = try sub_typ env t t' [] with Sub e ->
            raise (Sub (Struct(l, e))) in
          (l, t'), zs1 @ zs2, (l, IL.AppE(f, IL.DotE(e1, l)))
        ) rest in
      let rest' = List.map (fun (lt, _, _) -> lt) subs in
      let zs' = List.concat (List.map (fun (_, zs, _) -> zs) subs) in
      let er' = er @ List.map (fun (_, _, le) -> le) subs in
      if not (resolve_typ z2 (StrT(join_row rest' tl1))) then
        raise (Sub (Mismatch(StrT(join_row rest' tl1), t2)));
      ts, zs0 @ zs @ zs',
      if tl1 = None then IL.TupE(er') else IL.ExtE(e1, List.map fst r1, er')
    | _ ->
      let ok = same ||
        (match tl1 with
        | Some t1 ->
          (match norm_typ t1 with InferT(z1) -> resolve_typ z1 t2 | _ -> false)
        | None -> false) in
      if not ok then raise (Sub (Mismatch(StrT tr1, StrT tr2)));
      ts, zs0 @ zs, IL.ExtE(e1, List.map fst r1, er)

and sub_row env tr1 tr2 ps =
  match tr2 with
  | [] ->
    [], [], []
  | (l, t2)::tr2' ->
    Trace.sub (lazy ("[sub_row] l = " ^ l));
    let ts1, zs1, f =
      try sub_typ env (List.assoc l tr1) t2 ps with
      | Not_found -> raise (Sub (Struct(l, Missing)))
      | Sub e -> raise (Sub (Struct(l, e)))
    in
    let rec psubst p t =
      match p with
      | VarT(a, k) -> a, t
      | AppT(p', ts) -> psubst p' (LamT(List.map unvarT ts, t))
      | _ -> assert false
    in
    let su = List.map2 psubst (Lib.List.take (List.length ts1) ps) ts1 in
    let ps' = Lib.List.drop (List.length ts1) ps in
    let ts2, zs2, fs = sub_row env tr1 (subst_row su tr2') ps' in
    ts1 @ ts2, zs1 @ zs2, f::fs

and equal_typ env t1 t2 =
  Trace.sub (lazy ("[equal_typ] t1 = " ^ string_of_norm_typ t1));
  Trace.sub (lazy ("[equal_typ] t2 = " ^ string_of_norm_typ t2));
  let _, zs1, _ =
    try sub_typ env t1 t2 [] with Sub e -> raise (Sub (Left e)) in
  let _, zs2, _ =
    try sub_typ env t2 t1 [] with Sub e -> raise (Sub (Right e)) in
  zs1 @ zs2

and equal_extyp env s1 s2 =
  Trace.sub (lazy ("[equal_extyp] s1 = " ^ string_of_norm_extyp s1));
  Trace.sub (lazy ("[equal_extyp] s2 = " ^ string_of_norm_extyp s2));
  let _, zs1, _ =
    try sub_extyp env s1 s2 [] with Sub e -> raise (Sub (Left e)) in
  let _, zs2, _ =
    try sub_extyp env s2 s1 [] with Sub e -> raise (Sub (Right e)) in
  zs1 @ zs2
