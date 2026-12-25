(*
 * (c) 2014 Andreas Rossberg
 * Modified: rows; see rows/NOTES.md
 *)

(* Syntax *)

type var = string
type lab = string

module Env = Map.Make(String)
type env = value Env.t

and exp =
  | VarE of var
  | PrimE of Prim.const
  | IfE of exp * exp * exp
  | LamE of var * exp
  | AppE of exp * exp
  | TupE of (lab * exp) list
  | DotE of exp * lab
  | ExtE of exp * lab list * (lab * exp) list
  | RecE of var * exp
  | LetE of exp * var * exp

and value =
  | PrimV of Prim.const
  | TupV of (lab * value) list
  | FunV of env * var * exp
  | RecV of value option ref


(* String conversion *)

let rec string_of_value = function
  | PrimV(c) -> Prim.string_of_const c
  | TupV(vs) -> "[" ^ String.concat ", " (List.map (fun (l, v) -> l ^ " = " ^ string_of_value v) vs) ^ "]"
  | FunV(env, x, e) -> "(\\" ^ x ^ "...)"
  | RecV(r) ->
    match !r with
    | Some v -> string_of_value v
    | None -> "_"


(* Evaluation *)

exception Error of string

let rec consts_of_value = function
  | PrimV(c) -> [c]
  | TupV(vs) -> List.map (fun (_, v) -> List.hd (consts_of_value v)) vs
  | v -> raise (Error ("AppE2: " ^ string_of_value v))

let value_of_consts = function
  | [c] -> PrimV(c)
  | cs -> TupV(List.mapi (fun i c -> "_" ^ string_of_int (i + 1), PrimV(c)) cs)

let rec unroll = function
  | RecV(r) ->
    (match !r with
    | Some v -> unroll v
    | None -> raise (Error "RecE: _")
    )
  | v -> v

let rec eval env e = unroll (eval' env e)

and eval' env = function
  | VarE(x) ->
    (try Env.find x env with Not_found -> raise (Error ("VarE: " ^ x)))
  | PrimE(c) -> PrimV(c)
  | IfE(e1, e2, e3) ->
    (match eval env e1 with
    | PrimV(Prim.BoolV(b)) -> eval env (if b then e2 else e3)
    | v -> raise (Error ("IfE: " ^ string_of_value v))
    )
  | LamE(x, e) -> FunV(env, x, e)
  | AppE(e1, e2) ->
    (match eval env e1, eval env e2 with
    | FunV(env', x, e), v2 -> eval (Env.add x v2 env') e
    | PrimV(Prim.FunV f), v2 -> value_of_consts (f.Prim.fn (consts_of_value v2))
    | v1, _ -> raise (Error ("AppE1: " ^ string_of_value v1))
    )
  | TupE(er) -> TupV(List.map (fun (l, e) -> l, eval env e) er)
  | ExtE(e, ls, er) ->
    (match eval env e with
    | TupV(vr) ->
      TupV(List.sort (fun (l1, _) (l2, _) -> compare l1 l2)
        (List.filter (fun (l, _) -> not (List.mem l ls)) vr
          @ List.map (fun (l, e) -> l, eval env e) er))
    | v -> raise (Error ("ExtE: " ^ string_of_value v))
    )
  | DotE(e, l) ->
    (match eval env e with
    | TupV(vr) ->
      (try List.assoc l vr with Not_found -> raise (Error ("DotE: label " ^ l)))
    | v -> raise (Error ("DotE: " ^ string_of_value v))
    )
  | RecE(x, e) ->
    let r = ref None in
    let v = eval (Env.add x (RecV(r)) env) e in
    r := Some v;
    v
  | LetE(e1, x, e2) -> let v1 = eval env e1 in eval (Env.add x v1 env) e2
