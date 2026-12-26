#!/usr/bin/env python3
"""Search for programs whose inferred type misses a typing (docs/inference.md).

Two independent implementations of one small language, a core of 1ML with rests:
* `Decl`: all ground types of a program, by guessing the types of unannotated parameters from a finite universe;
* `Infer`: one type scheme, by unification with row variables, `lacks` constraints and scopes for abstract types.
A ground type that is not an instance of the inferred scheme is a counterexample to most general types.
Truncating the universe can only hide counterexamples, never invent them.

Switches turn single rules off, to see that the search finds the counterexamples these rules are there for.
"""
import itertools, random, argparse, time

# --------------------------------------------------------------------- types
# ground: 'int' | 'bool' | '@A' (abstract) | ('->',s,t) | ('=',s) | ('{}',((l,s),...)) with labels sorted
def rec(d): return ('{}', tuple(sorted(d.items())))
def arr(a, b): return ('->', a, b)
def show(t):
    if isinstance(t, str): return t
    if t[0] == '->':
        a = show(t[1]); return f"({a})->{show(t[2])}" if not isinstance(t[1], str) and t[1][0] == '->' else f"{a}->{show(t[2])}"
    if t[0] == '=': return f"[={show(t[1])}]"
    return '{' + '; '.join(f"{l}:{show(s)}" for l, s in t[1]) + '}'

# written types and functor signatures: as ground types, plus ('var',name), and ('{}',fields,restname|None)
def R(rest=None, **f): return ('{}', tuple(sorted(f.items())), rest)
V = lambda a: ('var', a)
class Functor:
    """forall vars, rests. dom => cod; `lacks`: labels a rest must not contain."""
    def __init__(s, dom, cod, lacks={}): s.dom, s.cod, s.lacks = dom, cod, lacks

I, B = 'int', 'bool'
FUNCTORS = {
  'F':  Functor(R(t=('=', V('a')), v=V('a')), R(w=V('a'))),                        # {type t; v : t} => {w : t}
  'K':  Functor(R('r', a=I), R('r', a=I)),                                         # {a : int; ...} => {a : int; ...X}
  'T':  Functor(R('r', t=('=', V('a')), v=V('a')), R('r', t=('=', V('a')), v=V('a'))),
  'C':  Functor(R('r', a=I), R('r', a=I, b=I), {'r': {'b'}}),                       # adds b
  'P':  Functor(R('r'), arr(R('r'), I)),                                           # {...} => {...X} -> int
  'N':  Functor(R(t=('=', V('a')), v=arr(V('a'), I)), arr(V('a'), I)),
}
WRITTEN = {'{a}': R(a=I), '{b}->int': arr(R(b=I), I), 'int->{a}': arr(I, R(a=I)), '{a:{b}}': R(a=R(b=I)), '{}': R(),
           '{a:{b}->int}': R(a=arr(R(b=I), I))}
CONSTS = {
  'one': I, 'tt': B,
  'M': rec({'t': ('=', '@A'), 'v': '@A', 'a': I}),
  'h': arr(arr(rec({'b': I}), I), I), 'g': arr(rec({'a': I}), I), 'k0': arr(rec({}), I),
}
HIDDEN = rec({'t': ('=', '@L'), 'v': '@L', 'u': arr('@L', I)})   # what `open` brings, with @L local

def rename(t, b):
    if isinstance(t, str): return b if t == '@L' else t
    if t[0] == '{}': return ('{}', tuple((l, rename(x, b)) for l, x in t[1]))
    return (t[0],) + tuple(rename(x, b) for x in t[1:])
def mentions(t, a):
    if isinstance(t, str): return t == a
    if t[0] == '->': return mentions(t[1], a) or mentions(t[2], a)
    if t[0] == '=': return mentions(t[1], a)
    return any(mentions(s, a) for _, s in t[1])

# --------------------------------------------------------------------- options
class Opt:
    contra = False     # a written type may drop fields in what a function takes
    appdrop = False    # any application may drop fields of its argument
    dropclash = False  # a field that a rest must not contain is dropped
    blur = False       # `with` may replace a field or add it
    inexact = False    # a rest may be less than what is left over
    undet = False      # the result of a generative functor need not be fully determined
RULES = ('contra', 'appdrop', 'dropclash', 'blur', 'inexact', 'undet')
OPT = Opt()

# --------------------------------------------------------------------- universe
def universe(depth2):
    base = [I, '@A']
    r1 = [rec({})] + [rec({l: s}) for l in 'ab' for s in base] + [rec({'a': x, 'b': y}) for x in base for y in base]
    r1 += [rec({'v': I}), rec({'v': '@A'}), rec({'t': ('=', I), 'v': I}), rec({'t': ('=', '@A'), 'v': '@A'}),
           rec({'t': ('=', '@A'), 'v': '@A', 'a': I}), rec({'t': ('=', I), 'v': I, 'a': I})]
    small = base + r1[:7]
    a1 = [arr(x, y) for x in small for y in base] + [arr(I, r) for r in r1[:7]] + [arr(r, r) for r in r1]
    u = base + [('=', I), ('=', '@A')] + r1 + a1
    if depth2:
        u += [arr(a, I) for a in a1[:14]] + [arr(x, arr(y, I)) for x in small[:6] for y in small[:6]]
        u += [rec({'a': r}) for r in small[2:7]] + [rec({'a': a}) for a in a1[:10]] + [rec({'a': rec({'b': I}), 'b': I})]
        u += [rec({'t': ('=', r), 'v': r}) for r in small[2:7]] + [rec({'v': a}) for a in a1[:10]]
    return list(dict.fromkeys(u))

# --------------------------------------------------------------------- ground subtyping and matching
def sub(s, t, contra):
    """s <= t; what functions take is compared by equality unless `contra`."""
    if s == t: return True
    if isinstance(s, str) or isinstance(t, str) or s[0] != t[0]: return False
    if s[0] == '->': return (sub(t[1], s[1], contra) if contra else s[1] == t[1]) and sub(s[2], t[2], contra)
    if s[0] == '{}':
        d = dict(s[1]); return all(l in d and sub(d[l], x, contra) for l, x in t[1])
    return False

def match(s, p, env, lacks):
    """All ways to fill in the variables of the written type p so that s fits it. env: dict; yields dicts."""
    if isinstance(p, str):
        if s == p: yield env
    elif p[0] == 'var':
        if p[1] in env:
            if env[p[1]] == s: yield env
        else: yield {**env, p[1]: s}
    elif p[0] == '=':
        if not isinstance(s, str) and s[0] == '=': yield from match(s[1], p[1], env, lacks)
    elif p[0] == '->':
        if not isinstance(s, str) and s[0] == '->':
            if OPT.contra:
                d = inst(p[1], env)
                if d is not None and sub(d, s[1], True): yield from match(s[2], p[2], env, lacks)
            else:
                for e in match_eq(s[1], p[1], env): yield from match(s[2], p[2], e, lacks)
    else:
        if isinstance(s, str) or s[0] != '{}': return
        d = dict(s[1]); envs = [env]
        fs = sorted(p[1], key=lambda f: 0 if not isinstance(f[1], str) and f[1][0] == '=' else 1)
        for l, q in fs:
            if l not in d: return
            envs = [e2 for e in envs for e2 in match(d[l], q, e, lacks)]
        if p[2]:
            left = {l: x for l, x in s[1] if l not in dict(p[1])}
            bad = lacks.get(p[2], set()) & set(left)
            if bad:
                if not OPT.dropclash: return
                left = {l: x for l, x in left.items() if l not in bad}
            opts = [left]
            if OPT.inexact:
                ks = list(left); opts = [{l: left[l] for l in c} for n in range(len(ks) + 1) for c in itertools.combinations(ks, n)]
            for e in envs:
                for o in opts:
                    if p[2] not in e: yield {**e, p[2]: rec(o)}
                    elif e[p[2]] == rec(o): yield e
        else: yield from envs

def match_eq(s, p, env):
    if isinstance(p, str) or p[0] in ('var', '='):
        yield from match(s, p, env, {})
    elif p[0] == '->':
        if not isinstance(s, str) and s[0] == '->':
            for e in match_eq(s[1], p[1], env): yield from match_eq(s[2], p[2], e)
    else:
        if isinstance(s, str) or s[0] != '{}': return
        d = dict(s[1]); f = dict(p[1])
        if not set(f) <= set(d) or (not p[2] and set(f) != set(d)): return
        envs = [env]
        for l, q in p[1]: envs = [e2 for e in envs for e2 in match_eq(d[l], q, e)]
        if p[2]:
            left = rec({l: x for l, x in s[1] if l not in f})
            envs = [{**e, p[2]: left} for e in envs if e.get(p[2], left) == left]
        yield from envs

def inst(p, env):
    if isinstance(p, str): return p
    if p[0] == 'var': return env.get(p[1])
    if p[0] == '=':
        x = inst(p[1], env); return None if x is None else ('=', x)
    if p[0] == '->':
        a, b = inst(p[1], env), inst(p[2], env); return None if a is None or b is None else arr(a, b)
    d = {l: inst(q, env) for l, q in p[1]}
    if None in d.values(): return None
    if p[2]:
        if p[2] not in env: return None
        d.update(dict(env[p[2]][1]))
    return rec(d)

# --------------------------------------------------------------------- programs
# ('x',n) ('c',name) ('F',name) ('lam',e) ('app',f,e) ('rec',((l,e),..)) ('dot',e,l) ('ext',e,l,e2) ('set',e,l,e2)
# ('with',e,l,e2) ('asc',e,T) ('let',e1,e2) ('open',e)
# ('gen',e1,e2): G = fun () => (open Hidden; e1); C = G (); D = G (); e2     (D is variable 0, C is variable 1)
#      variables are de Bruijn indices
def pp(e, n=0):
    k = e[0]; nm = lambda i: 'xyzuvw'[i] if i < 6 else f'x{i}'
    if k == 'x': return nm(n - 1 - e[1])
    if k in 'cF': return e[1]
    if k == 'lam': return f"(fun {nm(n)} => {pp(e[1], n+1)})"
    if k == 'app': return f"{pp(e[1], n)} ({pp(e[2], n)})"
    if k == 'rec': return '{' + '; '.join(f"{l} = {pp(x, n)}" for l, x in e[1]) + '}'
    if k == 'dot': return f"{pp(e[1], n)}.{e[2]}"
    if k == 'ext': return f"{{include {pp(e[1], n)}; {e[2]} = {pp(e[3], n)}}}"
    if k == 'set': return f"{{include {pp(e[1], n)}; override {e[2]} = {pp(e[3], n)}}}"
    if k == 'with': return f"{{include {pp(e[1], n)}; {e[2]} =? {pp(e[3], n)}}}"
    if k == 'asc': return f"({pp(e[1], n)} : {e[2]})"
    if k == 'let': return f"let {nm(n)} = {pp(e[1], n)} in {pp(e[2], n+1)}"
    if k == 'open': return f"let open {nm(n)} = Hidden in {pp(e[1], n+1)}"
    if k == 'gen': return f"let G () = (open {nm(n)} = Hidden in {pp(e[1], n+1)}); {nm(n)} = G (); {nm(n+1)} = G () in {pp(e[2], n+2)}"

def is_value(e):
    k = e[0]
    if k in ('x', 'c', 'F', 'lam'): return True
    if k == 'rec': return all(is_value(x) for _, x in e[1])
    if k in ('dot', 'asc'): return is_value(e[1])
    if k in ('ext', 'set', 'with'): return is_value(e[1]) and is_value(e[3])
    return False

def subst(e, j, v):
    """replace variable j by the closed-over v (v lives outside the binder j)"""
    k = e[0]
    if k == 'x': return shift(v, j) if e[1] == j else (('x', e[1] - 1) if e[1] > j else e)
    if k in 'cF': return e
    if k in ('lam', 'open'): return (k, subst(e[1], j + 1, v))
    if k == 'let': return (k, subst(e[1], j, v), subst(e[2], j + 1, v))
    if k == 'gen': return (k, subst(e[1], j + 1, v), subst(e[2], j + 2, v))
    if k == 'app': return (k, subst(e[1], j, v), subst(e[2], j, v))
    if k == 'rec': return (k, tuple((l, subst(x, j, v)) for l, x in e[1]))
    if k in ('dot', 'asc'): return (k, subst(e[1], j, v), e[2])
    return (k, subst(e[1], j, v), e[2], subst(e[3], j, v))
def shift(e, n, c=0):
    k = e[0]
    if n == 0: return e
    if k == 'x': return ('x', e[1] + n) if e[1] >= c else e
    if k in 'cF': return e
    if k in ('lam', 'open'): return (k, shift(e[1], n, c + 1))
    if k == 'let': return (k, shift(e[1], n, c), shift(e[2], n, c + 1))
    if k == 'gen': return (k, shift(e[1], n, c + 1), shift(e[2], n, c + 2))
    if k == 'app': return (k, shift(e[1], n, c), shift(e[2], n, c))
    if k == 'rec': return (k, tuple((l, shift(x, n, c)) for l, x in e[1]))
    if k in ('dot', 'asc'): return (k, shift(e[1], n, c), e[2])
    return (k, shift(e[1], n, c), e[2], shift(e[3], n, c))
def fv(e, d=0):
    k = e[0]
    if k == 'x': return {e[1] - d} if e[1] >= d else set()
    if k in 'cF': return set()
    if k in ('lam', 'open'): return fv(e[1], d + 1)
    if k == 'let': return fv(e[1], d) | fv(e[2], d + 1)
    if k == 'gen': return fv(e[1], d + 1) | fv(e[2], d + 2)
    if k == 'app': return fv(e[1], d) | fv(e[2], d)
    if k == 'rec': return set().union(*[fv(x, d) for _, x in e[1]]) if e[1] else set()
    if k in ('dot', 'asc'): return fv(e[1], d)
    return fv(e[1], d) | fv(e[3], d)

# --------------------------------------------------------------------- declarative: all ground types
class TooBig(Exception): pass
class Decl:
    LIMIT = 3000        # typings of one expression; a program that needs more is skipped
    CACHE = 1000000     # typings kept in all
    def __init__(s, U): s.U = U; s.memo = {}; s.finst = {}; s.kept = 0; s.steps = 0; s.UL = U + ['@L', rec({'v': '@L'}), arr('@L', '@L'), arr('@L', I), HIDDEN]
    def functor_types(s, name):
        """a functor as a small value: ground instances with exactly its fields"""
        if name not in s.finst:
            F = FUNCTORS[name]; out = set()
            for u in s.U:
                for env in match_eq(u, F.dom, {}):
                    if any(F.lacks.get(r, set()) & set(dict(env[r][1])) for r in F.lacks if r in env): continue
                    c = inst(F.cod, env)
                    if c is not None: out.add(arr(u, c))
            s.finst[name] = out
        return s.finst[name]
    def types(s, g, e):
        key = (e, HIDDEN in g, tuple((i, g[i]) for i in sorted(fv(e)))); r = s.memo.get(key)
        if r is None:
            s.steps += 1
            if s.steps > 20000: raise TooBig
            r = s.go(g, e)
            if len(r) > s.LIMIT: raise TooBig
            r = frozenset(r); s.memo[key] = r; s.kept += len(r) + 1
        return r
    def go(s, g, e):
        k = e[0]
        if k == 'x': return {g[e[1]]}
        if k == 'c': return {CONSTS[e[1]]}
        if k == 'F': return s.functor_types(e[1])
        if k == 'lam': 
            out = set()
            for u in (s.UL if HIDDEN in g else s.U):
                out.update(arr(u, t) for t in s.types((u,) + g, e[1]))
                if len(out) > s.LIMIT: raise TooBig
            return out
        if k == 'app':
            args = s.types(g, e[2]); out = set()
            if not args: return out
            if e[1][0] == 'F':
                F = FUNCTORS[e[1][1]]
                for a in args:
                    for env in match(a, F.dom, {}, F.lacks):
                        c = inst(F.cod, env)
                        if c is not None: out.add(c)
                return out
            for f in s.types(g, e[1]):
                if isinstance(f, str) or f[0] != '->': continue
                if f[1] in args or OPT.appdrop and any(sub(a, f[1], True) for a in args): out.add(f[2])
            return out
        if k == 'rec':
            outs = [{}]
            for l, x in e[1]:
                ts = s.types(g, x)
                if len(outs) * len(ts) > s.LIMIT: raise TooBig
                outs = [{**d, l: t} for d in outs for t in ts]
            return {rec(d) for d in outs}
        if k == 'dot': return {dict(t[1])[e[2]] for t in s.types(g, e[1]) if t[0] == '{}' and e[2] in dict(t[1])}
        if k in ('ext', 'set', 'with'):
            out = set()
            for t in s.types(g, e[1]):
                if t[0] != '{}': continue
                has = e[2] in dict(t[1])
                if k == 'ext' and has or k == 'set' and not has: continue
                for x in s.types(g, e[3]): out.add(rec({**dict(t[1]), e[2]: x}))
                if len(out) > s.LIMIT: raise TooBig
            return out
        if k == 'asc':
            p = WRITTEN[e[2]]
            return {inst(p, {})} if any(True for t in s.types(g, e[1]) for _ in match(t, p, {}, {})) else set()
        if k == 'let':
            if is_value(e[1]): return s.types(g, subst(e[2], 0, e[1])) if s.types(g, e[1]) else set()
            return {t for u in s.types(g, e[1]) for t in s.types((u,) + g, e[2])}
        if k in ('open', 'gen') and any(mentions(t, a) for t in g for a in ('@L', '@L1', '@L2')): raise TooBig   # one at a time
        if k == 'gen':
            ts = s.types((HIDDEN,) + g, e[1]); out = set()
            if is_value(e[1]): pairs = itertools.product(ts, ts)
            elif OPT.undet or len(ts) == 1: pairs = ((t, t) for t in ts)
            else: return out
            if len(ts) > 60: raise TooBig
            for c, d in pairs:
                c, d = rename(c, '@L1'), rename(d, '@L2')
                out.update(t for t in s.types((d, c) + g, e[2]) if not mentions(t, '@L1') and not mentions(t, '@L2'))
            return out
        if k == 'open': return {t for t in s.types((HIDDEN,) + g, e[1]) if not mentions(t, '@L')}

# --------------------------------------------------------------------- inference
class Fail(Exception): pass
class U:                                   # unknown type
    __slots__ = ('ref', 'lev'); 
    def __init__(s, lev): s.ref = None; s.lev = lev
class Row:                                 # unknown rest
    __slots__ = ('ref', 'lev', 'lacks')
    def __init__(s, lev, lacks): s.ref = None; s.lev = lev; s.lacks = frozenset(lacks)
# types: str | ('->',a,b) | ('=',a) | ('{}',dict,rest) | U.   ref of a Row: (dict, rest)
class Infer:
    def __init__(s): s.lams = []; s.loc = 0; s.depth = 0; s.skolem = {}
    def u(s): return U(s.depth)
    def row(s, lacks): return Row(s.depth, lacks)
    def norm(s, t):
        while isinstance(t, U) and t.ref is not None: t = t.ref
        if isinstance(t, tuple) and t[0] == '{}':
            d, r = dict(t[1]), t[2]
            while r is not None and r.ref is not None: d.update(r.ref[0]); r = r.ref[1]
            return ('{}', d, r)
        return t
    def occurs(s, v, t):
        """occurs check; lower levels; keep local abstract types inside"""
        t = s.norm(t)
        if t is v: raise Fail('occurs')
        if isinstance(t, U): t.lev = min(t.lev, v.lev)
        elif isinstance(t, str):
            if t in s.skolem and s.skolem[t] > v.lev: raise Fail('scope')
        elif t[0] == '{}':
            for x in t[1].values(): s.occurs(v, x)
            if t[2] is not None:
                if t[2] is v: raise Fail('occurs')
                t[2].lev = min(t[2].lev, v.lev)
        else:
            for x in t[1:]: s.occurs(v, x)
    def bindrow(s, r, d, rest):
        d = dict(d)
        while rest is not None and rest.ref is not None: d.update(rest.ref[0]); rest = rest.ref[1]   # may be bound by now
        if set(d) & r.lacks: raise Fail('lacks')
        for x in d.values(): s.occurs(r, x)
        if rest is r:
            if d: raise Fail('occurs')
            return
        if rest is not None:
            n = Row(min(rest.lev, r.lev), rest.lacks | r.lacks); rest.ref = ({}, n); rest = n
        r.ref = (d, rest)
    def unify(s, a, b):
        a, b = s.norm(a), s.norm(b)
        if a is b: return
        if isinstance(a, U): s.occurs(a, b); a.ref = b; return
        if isinstance(b, U): s.occurs(b, a); b.ref = a; return
        if isinstance(a, str) or isinstance(b, str):
            if a != b: raise Fail('mismatch')
            return
        if a[0] != b[0]: raise Fail('mismatch')
        if a[0] != '{}':
            for x, y in zip(a[1:], b[1:]): s.unify(x, y)
            return
        for l in set(a[1]) & set(b[1]): s.unify(a[1][l], b[1][l])
        a, b = s.norm(a), s.norm(b)
        oa = {l: x for l, x in a[1].items() if l not in b[1]}; ob = {l: x for l, x in b[1].items() if l not in a[1]}
        ra, rb = a[2], b[2]
        if ra is rb:
            if oa or ob: raise Fail('rows')
            return
        if ra is None and rb is None:
            if oa or ob: raise Fail('fields')
        elif ra is None:
            if ob: raise Fail('fields')
            s.bindrow(rb, oa, None)
        elif rb is None:
            if oa: raise Fail('fields')
            s.bindrow(ra, ob, None)
        else:
            n = Row(min(ra.lev, rb.lev), ra.lacks | rb.lacks | set(oa) | set(ob))
            s.bindrow(ra, ob, n); s.bindrow(rb, oa, n)
    def conv(s, t):
        """ground to internal"""
        if isinstance(t, str): return t
        if t[0] == '{}': return ('{}', {l: s.conv(x) for l, x in t[1]}, None)
        return (t[0],) + tuple(s.conv(x) for x in t[1:])
    def inst(s, p, env, lacks):
        if isinstance(p, str): return p
        if p[0] == 'var': return env.setdefault(p[1], s.u())
        if p[0] == '{}':
            r = None
            if p[2]: r = env.setdefault(p[2], s.row(set(dict(p[1])) | lacks.get(p[2], set())))
            return ('{}', {l: s.inst(x, env, lacks) for l, x in p[1]}, r)
        return (p[0],) + tuple(s.inst(x, env, lacks) for x in p[1:])
    def fit(s, t, p, env, lacks):
        """t fits the written type p: fields may be dropped in records and in results"""
        if isinstance(p, str) or p[0] in ('var', '='): s.unify(t, s.inst(p, env, lacks))
        elif p[0] == '->':
            c = s.u(); s.unify(t, ('->', s.inst(p[1], env, lacks), c)); s.fit(c, p[2], env, lacks)
        else:
            fs = {l: s.u() for l, _ in p[1]}
            r = env.setdefault(p[2], s.row(set(fs) | lacks.get(p[2], set()))) if p[2] else s.row(fs)
            s.unify(t, ('{}', fs, r))
            for l, q in p[1]: s.fit(fs[l], q, env, lacks)
    def gen(s, t):
        """generalise what is deeper than the current level; a scheme is (type, set of generic unknowns)"""
        q = set()
        def go(t):
            t = s.norm(t)
            if isinstance(t, U):
                if t.lev > s.depth: q.add(t)
            elif isinstance(t, tuple):
                if t[0] == '{}':
                    for x in t[1].values(): go(x)
                    if t[2] is not None and t[2].lev > s.depth: q.add(t[2])
                else:
                    for x in t[1:]: go(x)
        go(t); return (t, q)
    def instantiate(s, sch):
        t, q = sch; m = {}
        if not q: return t
        def go(t):
            t = s.norm(t)
            if isinstance(t, U): return m.setdefault(t, s.u()) if t in q else t
            if isinstance(t, str): return t
            if t[0] == '{}':
                r = t[2]
                if r is not None and r in q: r = m.setdefault(r, s.row(r.lacks))
                return ('{}', {l: go(x) for l, x in t[1].items()}, r)
            return (t[0],) + tuple(go(x) for x in t[1:])
        return go(t)
    def ty(s, g, e):
        k = e[0]
        if k == 'x': return s.instantiate(g[e[1]])
        if k == 'c': return s.conv(CONSTS[e[1]])
        if k == 'F':
            F = FUNCTORS[e[1]]; env = {}; d = s.inst(F.dom, env, F.lacks); s.lams.append(d); return ('->', d, s.inst(F.cod, env, F.lacks))
        if k == 'lam':
            a = s.u(); s.lams.append(a); return ('->', a, s.ty(((a, ()),) + g, e[1]))
        if k == 'app':
            if e[1][0] == 'F':
                F = FUNCTORS[e[1][1]]; env = {}
                t = s.ty(g, e[2]); s.fit(t, F.dom, env, F.lacks); return s.inst(F.cod, env, F.lacks)
            f = s.ty(g, e[1]); a = s.ty(g, e[2]); r = s.u(); s.unify(f, ('->', a, r)); return r
        if k == 'rec': return ('{}', {l: s.ty(g, x) for l, x in e[1]}, None)
        if k == 'dot':
            t = s.ty(g, e[1]); x = s.u(); s.unify(t, ('{}', {e[2]: x}, s.row({e[2]}))); return x
        if k in ('ext', 'with', 'set'):
            t = s.ty(g, e[1]); x = s.ty(g, e[3]); r = s.row({e[2]})
            s.unify(t, ('{}', {e[2]: s.u()} if k == 'set' else {}, r)); return ('{}', {e[2]: x}, r)
        if k == 'asc':
            p = WRITTEN[e[2]]; s.fit(s.ty(g, e[1]), p, {}, {}); return s.inst(p, {}, {})
        if k == 'let' and e[1][0] == 'F': return s.ty(g, subst(e[2], 0, e[1]))    # keeps its signature
        if k == 'let':
            s.depth += 1; t = s.ty(g, e[1]); s.depth -= 1
            sch = s.gen(t) if is_value(e[1]) else s.lower(t)
            return s.ty((sch,) + g, e[2])
        if k == 'gen':
            s.loc += 1; n = f'@L{s.loc}'; s.depth += 1; s.skolem[n] = s.depth
            t = s.ty(((s.renamed(s.conv(HIDDEN), '@L', n), ()),) + g, e[1]); s.depth -= 1
            t, q = s.gen(t)
            if not is_value(e[1]):
                if q and not OPT.undet: raise Fail('undetermined')
                for v in q: v.lev = s.depth
                q = ()
            s.depth += 1
            for i in '12': s.skolem[n + i + "'"] = s.depth
            x = s.ty(((s.renamed(t, n, n + "2'"), q), (s.renamed(t, n, n + "1'"), q)) + g, e[2]); s.depth -= 1
            v = s.u(); s.unify(v, x); return v
        if k == 'open':
            s.loc += 1; n = f'@L{s.loc}'; s.depth += 1; s.skolem[n] = s.depth
            def ren(t): return n if t == '@L' else t if isinstance(t, str) else (t[0], {l: ren(x) for l, x in t[1].items()}, t[2]) if t[0] == '{}' else (t[0],) + tuple(ren(x) for x in t[1:])
            t = s.ty(((ren(s.conv(HIDDEN)), ()),) + g, e[1]); s.depth -= 1
            v = s.u(); s.unify(v, t); return v
    def renamed(s, t, a, b):
        t = s.norm(t)
        if isinstance(t, U): return t
        if isinstance(t, str): return b if t == a else t
        if t[0] == '{}': return ('{}', {l: s.renamed(x, a, b) for l, x in t[1].items()}, t[2])
        return (t[0],) + tuple(s.renamed(x, a, b) for x in t[1:])
    def lower(s, t):
        v = s.u(); s.unify(v, t); return (t, ())
    def scheme(s, e):
        s.depth = 0; t = s.ty((), e); return s.norm(t)

def ground(I_, t):
    """the instance with int for every unknown type and nothing for every unknown rest"""
    t = I_.norm(t)
    if isinstance(t, U): return I
    if isinstance(t, str): return '@L' if t in I_.skolem else t
    if t[0] == '{}': return rec({l: ground(I_, x) for l, x in t[1].items()})
    return (t[0],) + tuple(ground(I_, x) for x in t[1:])
def sound(e, i, t):
    """does the brute force side find an instance of the inferred type, if told the types of the parameters?
    Not for `let` and `gen`, where one parameter has many types. None: too big"""
    if uses(e, 'let') or uses(e, 'gen'): return None
    D = Decl(list({ground(i, a) for a in i.lams})); D.UL = D.U
    try: return ground(i, t) in D.types((), e)
    except TooBig: return None

def has_instance(I_, t, ground):
    """is the ground type an instance of t?"""
    m = {}
    def go(t, g):
        t = I_.norm(t)
        if isinstance(t, U):
            if t in m: return m[t] == g
            m[t] = g; return True
        if isinstance(t, str) or isinstance(g, str): return t == g
        if t[0] != g[0]: return False
        if t[0] != '{}': return all(go(x, y) for x, y in zip(t[1:], g[1:]))
        d = dict(g[1])
        if not set(t[1]) <= set(d): return False
        if not all(go(x, d[l]) for l, x in t[1].items()): return False
        left = tuple(sorted((l, x) for l, x in d.items() if l not in t[1]))
        r = t[2]
        if r is None: return not left
        if {l for l, _ in left} & r.lacks: return False
        if r in m: return m[r] == left
        m[r] = left; return True
    return go(t, ground)

def showi(I_, t, names=None):
    names = {} if names is None else names
    t = I_.norm(t)
    if isinstance(t, U): return names.setdefault(t, f"'{chr(97+len(names))}")
    if isinstance(t, str): return t
    if t[0] == '->': return f"({showi(I_, t[1], names)} -> {showi(I_, t[2], names)})"
    if t[0] == '=': return f"[={showi(I_, t[1], names)}]"
    f = [f"{l}:{showi(I_, x, names)}" for l, x in sorted(t[1].items())]
    if t[2] is not None: f.append('..' + names.setdefault(t[2], f"'{chr(97+len(names))}") + '\\' + ''.join(sorted(t[2].lacks)))
    return '{' + '; '.join(f) + '}'

# --------------------------------------------------------------------- checking one program
def check(D, e):
    """None if fine or untypable; else (kind, inferred, missed type)"""
    if D.kept > D.CACHE: D.memo.clear(); D.kept = 0
    D.steps = 0
    try: g = D.types((), e)
    except TooBig: return 'skipped'
    i = Infer()
    try: t = i.scheme(e)
    except Fail as x:
        # If inference is sound, an undetermined result does have two types, and rule E rejects it. The brute force side may
        # not know them, because its universe is finite.
        if str(x) == 'undetermined' and not OPT.undet: return 'undetermined' if g else None
        return ('fails', str(x), show(min(g, key=lambda z: len(show(z))))) if g else None
    except RecursionError: return None
    if sound(e, i, t) is False: return ('unsound', showi(i, t), show(ground(i, t)))
    miss = [z for z in g if not has_instance(i, t, z)]
    if miss: return ('misses', showi(i, t), show(min(miss, key=lambda z: len(show(z)))))
    if not g: return None
    return 'rests' if '..' in showi(i, t) else 'hidden' if uses(e, 'gen') or uses(e, 'open') else 'typed'
def uses(e, k): return isinstance(e, tuple) and (e[:1] == (k,) or any(uses(x, k) for x in e))

# --------------------------------------------------------------------- generating programs
def gen(rnd, n, size, forms):
    """a random program with n variables in scope and about this size"""
    if size <= 1:
        r = rnd.random()
        if n and r < .7: return ('x', rnd.randrange(n))
        if r < .76: return ('app', ('lam', ('x', 0)), ('lam', ('x', 0)))      # not determined, not generalised
        return ('c', rnd.choice(list(CONSTS))) if r < .93 else ('F', rnd.choice(list(FUNCTORS)))
    k = rnd.choice(forms); L = 'abtvu'
    def split(m):
        c = rnd.randint(1, max(1, m - 1)); return c, max(1, m - c)
    if k == 'lam': return (k, gen(rnd, n + 1, size - 1, forms))
    if k == 'open': return (k, gen(rnd, n + 1, size - 1, forms))
    if k == 'gen': a, b = split(size - 1); return (k, gen(rnd, n + 1, a, forms), gen(rnd, n + 2, b, forms))
    if k == 'app': a, b = split(size - 1); return (k, gen(rnd, n, a, forms), gen(rnd, n, b, forms))
    if k == 'Fapp': return ('app', ('F', rnd.choice(list(FUNCTORS))), gen(rnd, n, size - 1, forms))
    if k == 'capp': return ('app', ('c', rnd.choice(['h', 'g', 'k0'])), gen(rnd, n, size - 1, forms))
    if k == 'let': a, b = split(size - 1); return (k, gen(rnd, n, a, forms), gen(rnd, n + 1, b, forms))
    if k == 'rec':
        a, b = split(size - 1); return (k, (('a', gen(rnd, n, a, forms)), ('b', gen(rnd, n, b, forms)))) if rnd.random() < .8 else (k, (('a', gen(rnd, n, size - 1, forms)),))
    if k == 'dot': return (k, gen(rnd, n, size - 1, forms), rnd.choice(L))
    if k == 'asc': return (k, gen(rnd, n, size - 1, forms), rnd.choice(list(WRITTEN)))
    a, b = split(size - 1); return (k, gen(rnd, n, a, forms), rnd.choice('ab'), gen(rnd, n, b, forms))

FORMS = ['lam', 'lam', 'lam', 'app', 'app', 'Fapp', 'Fapp', 'capp', 'let', 'rec', 'rec', 'dot', 'dot', 'asc', 'ext', 'set', 'open', 'gen']

X, ID = (lambda i: ('x', i)), ('lam', ('x', 0))
_f = lambda **d: ('rec', tuple(sorted(d.items())))
KNOWN = {   # rule: the program from docs/inference.md that needs it
  'contra':    ('lam', _f(a=('asc', X(0), '{b}->int'), b=X(0))),
  'appdrop':   ('lam', _f(a=('app', ('c', 'h'), X(0)), b=X(0))),
  'dropclash': ('lam', _f(a=('app', ('F', 'C'), X(0)), b=X(0))),
  'blur':      ('lam', _f(a=('with', X(0), 'b', ('c', 'one')), b=X(0))),
  'inexact':   ('app', ('F', 'P'), ('c', 'M')),
  'undet':     ('gen', _f(a=X(0), b=('app', ID, ID)), ('app', ('dot', ('dot', X(1), 'a'), 'u'), ('app', ('dot', X(1), 'b'), ('dot', ('dot', X(1), 'a'), 'v')))),
}
def known(D):
    ok = True
    for name, e in KNOWN.items():
        for on in (False, True):
            for o in RULES: setattr(OPT, o, on and o == name)
            if name == 'blur' and not on: e = ('lam', _f(a=('ext', X(0), 'b', ('c', 'one')), b=X(0)))   # `=` for `=?`
            elif name == 'blur': e = KNOWN[name]
            D.memo.clear(); D.finst.clear(); r = check(D, e); good = isinstance(r, tuple) if on else not isinstance(r, tuple)
            ok &= good; print(f"{'ok ' if good else 'BAD'} {name:10} {'off' if on else 'on '} {pp(e)}\n        {r}")
    print('all as expected' if ok else 'UNEXPECTED RESULTS')
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--n', type=int, default=20000); ap.add_argument('--size', type=int, default=7)
    ap.add_argument('--seed', type=int, default=1); ap.add_argument('--show', type=int, default=5)
    ap.add_argument('--big', action='store_true', help='a larger universe')
    for o in RULES: ap.add_argument('--' + o, action='store_true')
    ap.add_argument('--focus', action='store_true', help='only functors that hide a type')
    ap.add_argument('--known', action='store_true', help='only check the programs of docs/inference.md')
    ap.add_argument('--time', type=int, default=300, help='stop and report after this many seconds')
    a = ap.parse_args(); end = time.time() + a.time
    if a.known: return known(Decl(universe(a.big)))
    for o in RULES: setattr(OPT, o, getattr(a, o))
    forms = FORMS + (['with'] * 2 if OPT.blur else [])
    forms_f = ['lam', 'app', 'app', 'app', 'dot', 'dot', 'dot', 'dot', 'let', 'rec', 'Fapp', 'ext']
    D = Decl(universe(a.big)); rnd = random.Random(a.seed)
    seen = set(); undet = 0; found = []; typed = 0; skipped = 0; kinds = {}
    while len(seen) < a.n and time.time() < end:
        if a.focus:     # a functor that hides a type and has a second component, called twice
            nv = lambda e: ('app', ('lam', ('x', 0)), e)
            b = gen(rnd, 1, rnd.randint(1, 4), forms_f); c = rnd.random()
            body = ('rec', (('a', ('x', 0)), ('b', nv(b) if c < .8 else b)))
            e = ('gen', body, gen(rnd, 2, rnd.randint(3, a.size), forms_f))
            if rnd.random() < .3: e = ('lam', shift(e, 1))
        else: e = gen(rnd, 0, rnd.randint(2, a.size), forms)
        if hash(e) in seen: continue
        seen.add(hash(e))
        if len(seen) > 6000000: break
        r = check(D, e)
        if isinstance(r, str) and r not in ('skipped', 'undetermined'): typed += 1; kinds[r] = kinds.get(r, 0) + 1
        elif r == 'skipped': skipped += 1
        elif r == 'undetermined': undet += 1
        elif r: typed += 1; found.append((len(pp(e)), pp(e), r))
    found.sort()
    print(f"{len(seen)} programs, {typed} typable ({kinds.get('rests', 0)} with a rest in the type, {kinds.get('hidden', 0)} others with a hidden type), {skipped} skipped (too many typings), {undet} rejected by rule E, {len(found)} counterexamples")
    for _, p, (k, t, m) in found[:a.show]: print(f"  {p}\n      inferred: {t}\n      but also: {m}   [{k}]")
if __name__ == '__main__': main()
