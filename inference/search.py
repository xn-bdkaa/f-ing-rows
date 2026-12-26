#!/usr/bin/env python3
"""Search for counterexamples to `PrincipalTypes` (OneML/Principal.lean).

`Decl` follows the rules of that file one by one: all types of a program, guessing parameter types from a finite set.
`Infer` infers one scheme, with levels for the scope of abstract types. The two share only the syntax and the ground types.
Abstract types and rests are numbered constants, as in the Lean file. Written paths `x.t` are included, for parameters and let-bound modules.
Findings:  misses/fails: inference misses a type;  unsound: brute force rejects an instance of the inferred type.
"""
import argparse, itertools, random, time

# ---------------------------------------------------------------- ground types
# 'int' 'bool' ('c',i) ('->',a,b) ('=',a) ('{}',((l,a),..),tail)   tail: None or i.   kinds: 'ty' or frozenset of lacking labels
I, B = 'int', 'bool'
def C(i): return ('c', i)
def rec(d, tail=None): return ('{}', tuple(sorted(d.items())), tail)
def arr(a, b): return ('->', a, b)
def tmap(t, f, g):
    """rebuild: f on type constants, g on tails, giving (dict, tail)"""
    if isinstance(t, str): return t
    if t[0] == 'c': return f(t[1])
    if t[0] == '{}':
        d = {l: tmap(a, f, g) for l, a in t[1]}; tl = None
        if t[2] is not None: e, tl = g(t[2]); d = {**dict(e), **d}
        return rec(d, tl)
    return (t[0],) + tuple(tmap(a, f, g) for a in t[1:])
def consts(t):
    if isinstance(t, str): return set()
    if t[0] == 'c': return {t[1]}
    if t[0] == '{}': return set().union(*[consts(a) for _, a in t[1]], set() if t[2] is None else {t[2]})
    return set().union(*[consts(a) for a in t[1:]])
def small(t, n): return all(i < n for i in consts(t))
def show(t):
    if isinstance(t, str): return t
    if t[0] == 'c': return f"@{t[1]}"
    if t[0] == '->': return f"({show(t[1])}->{show(t[2])})"
    if t[0] == '=': return f"[={show(t[1])}]"
    return '{' + '; '.join([f"{l}:{show(a)}" for l, a in t[1]] + ([] if t[2] is None else [f"...@{t[2]}"])) + '}'

# ---------------------------------------------------------------- written types and signatures
# int bool ('own',i) ('path',x,labels) ('->',a,b) ('=',a) ('{}',((l,a),..))    Sig: (types, fields, rest or None)
def O(i): return ('own', i)
def W(**f): return ('{}', tuple(sorted(f.items())))
def sig(types, rest=None, **f): return (tuple(types), tuple(sorted(f.items())), None if rest is None else frozenset(rest))
def labels(s): return set(s[0]) | {l for l, _ in s[1]}
def kinds(s): return ('ty',) * len(s[0]) + (() if s[2] is None else (frozenset(labels(s) | s[2]),))
SIGS = {
  '{}': sig([]), '{a}': sig([], a=I), '{...}': sig([], rest=''), '{a;...}': sig([], rest='', a=I), '{a;...\\b}': sig([], rest='b', a=I),
  '{t;v}': sig('t', v=O(0)), '{t;v;...}': sig('t', rest='', v=O(0)), '{t;v;...\\a}': sig('t', rest='a', v=O(0)),
  '{t;v;u}': sig('t', v=O(0), u=('->', O(0), I)), '{t;b:t->t}': sig('t', b=('->', O(0), O(0))), '{t;v;b:{a}}': sig('t', v=O(0), b=W(a=I)),
  '{a:{b}->int}': sig([], a=('->', W(b=I), I)), '{b:int->{a}}': sig([], b=('->', I, W(a=I))), '{t;...}': sig('t', rest=''),
}
def psig(x, ls): return f"{{v:{x}.{'.'.join(ls)}}}"

# ---------------------------------------------------------------- expressions
# ('x',i) int bool ('lam',e) ('app',f,e) ('emp',) ('ext',e,l,e2) ('drop',e,l) ('dot',e,l) ('typ',w) ('seal',e,S) ('let',e,e2)
# ('letF',S,e,e2) ('appF',i,e)      S: a name in SIGS, or ('at', x, l): {v : x.l}
def getsig(S): return SIGS[S] if isinstance(S, str) else ((), (('v', ('path', S[1], (S[2],))),), None)
def is_value(e):
    k = e[0]
    if e in (I, B) or k in ('x', 'lam', 'emp', 'typ'): return True
    if k == 'ext': return is_value(e[1]) and is_value(e[3])
    return k in ('drop', 'dot') and is_value(e[1])
def pw(w, nm):
    if isinstance(w, str): return w
    if w[0] == 'own': return f"own{w[1]}"
    if w[0] == 'path': return f"{nm(w[1])}.{'.'.join(w[2])}"
    if w[0] == '->': return f"({pw(w[1], nm)} -> {pw(w[2], nm)})"
    return str(w)
def pp(e, n=0):
    nm = lambda i: 'xyzuvwpqrs'[(n - 1 - i) % 10]
    if e in (I, B): return {I: '1', B: 'true'}[e]
    k = e[0]; ps = lambda S: S if isinstance(S, str) else f"{{v:{nm(S[1])}.{S[2]}}}"
    if k == 'x': return nm(e[1])
    if k == 'lam': return f"(fun {'xyzuvwpqrs'[n % 10]} => {pp(e[1], n + 1)})"
    if k == 'app': return f"{pp(e[1], n)} ({pp(e[2], n)})"
    if k == 'emp': return '{}'
    if k == 'ext': return f"{{{pp(e[1], n)}, {e[2]} = {pp(e[3], n)}}}"
    if k == 'drop': return f"{{{pp(e[1], n)} without {e[2]}}}"
    if k == 'dot': return f"{pp(e[1], n) if e[1][0] != 'app' else '(' + pp(e[1], n) + ')'}.{e[2]}"
    if k == 'typ': return f"[{pw(e[1], nm)}]"
    if k == 'seal': return f"({pp(e[1], n)} :> {ps(e[2])})"
    v = 'xyzuvwpqrs'[n % 10]
    if k == 'let': return f"let {v} = {pp(e[1], n)} in {pp(e[2], n + 1)}"
    if k == 'letF': return f"let {v.upper()} ({v} : {ps(e[1])}) = {pp(e[2], n + 1)} in {pp(e[3], n + 1)}"
    if k == 'appF': return f"{nm(e[1]).upper()} ({pp(e[2], n)})"

# ---------------------------------------------------------------- the rules
class TooBig(Exception): pass
WRONG = None   # one deliberate mistake, to see that the search notices:
MISTAKES = {'replace': '`include e; l = ..` may replace l', 'contra': 'fields may be dropped in what a function takes', 'clash': 'a field that a rest lacks is dropped',
  'inexact': 'a rest may be less than what is left over', 'early': 'inference: open types in a functor cannot mention the types that a call makes'}
class Decl:
    def __init__(s, guess=None, big=False, limit=1500, steps=30000):
        s.guess = guess; s.big = big; s.limit = limit; s.steps = steps; s.n = 0; s.memo = {}; s.uni = {}
    def universe(s, K):
        if s.guess is not None: return [t for t in s.guess if small(t, len(K))]
        if K not in s.uni:
            base = [I, B] + [C(i) for i, k in enumerate(K) if k == 'ty'][-3:]
            rows = [({}, i, k) for i, k in enumerate(K) if k != 'ty'][-2:]
            u = list(base) + [('=', a) for a in base if a != B] + [rec({})] + [rec({l: a}) for l in 'abv' for a in base if a != B]
            u += [rec({'a': I, 'b': I}), rec({'t': ('=', I), 'v': I}), rec({'t': ('=', I), 'v': I, 'b': I})] + [arr(a, b) for a in base for b in base if B not in (a, b) or a == b]
            u += [rec({'t': ('=', a), 'v': a}) for a in base[2:]] + [arr(rec({}), I), arr(rec({'b': I}), I), arr(rec({'a': I}), I), arr(I, rec({'a': I}))]
            for _, i, k in rows:
                u += [rec({}, i)] + [rec({l: I}, i) for l in 'ab' if l in k] + [arr(rec({}, i), I)]
            if s.big:
                r = [rec({}), rec({'a': I}), rec({'b': I}), rec({'a': I, 'b': I})]
                u += [arr(a, b) for a in r for b in r] + [rec({'a': a}) for a in r] + [rec({'a': arr(I, I)}), rec({'a': B, 'b': I}), rec({'a': I, 'b': B})]
                u += [arr(arr(a, I), I) for a in r + [I]] + [arr(arr(a, a), arr(a, a)) for a in base] + [rec({'b': a}) for a in r]
                u += [rec({'t': ('=', a), 'v': a, 'a': I}) for a in base] + [rec({'a': rec({'t': ('=', a), 'v': a})}) for a in base]
            s.uni[K] = list(dict.fromkeys(u))
        return s.uni[K]
    # entries: ('mono',t) | ('poly',e,Γ) | ('fct',S,e,Γ)
    def values(s, K, en):
        if en[0] == 'mono': return {en[1]}
        if en[0] == 'poly': return {t for ns, t in s.types(K, en[2], en[1])}
        return set()
    def means(s, K, G, own, w):
        """WTy.Is"""
        if isinstance(w, str): return {w}
        if w[0] == 'own': return {own(w[1])}
        if w[0] == 'path':
            out = set()
            for t in s.values(K, G[w[1]]) if w[1] < len(G) else ():
                for l in w[2]:
                    t = dict(t[1]).get(l) if t is not None and not isinstance(t, str) and t[0] == '{}' else None
                if t is not None and not isinstance(t, str) and t[0] == '=': out.add(t[1])
            return out
        if w[0] == '{}':
            outs = [{}]
            for l, a in w[1]: outs = [{**d, l: t} for d in outs for t in s.means(K, G, own, a)]
            return {rec(d) for d in outs}
        return {(w[0],) + p for p in itertools.product(*[s.means(K, G, own, a) for a in w[1:]])}
    def fits(s, K, G, own, w, t):
        """WTy.Fits"""
        if not isinstance(w, str) and w[0] == '->':
            return not isinstance(t, str) and t[0] == '->' and (t[1] in s.means(K, G, own, w[1]) or WRONG == 'contra' and any(s.wider(m, t[1]) for m in s.means(K, G, own, w[1]))) and s.fits(K, G, own, w[2], t[2])
        if not isinstance(w, str) and w[0] == '{}':
            return not isinstance(t, str) and t[0] == '{}' and all(l in dict(t[1]) and s.fits(K, G, own, a, dict(t[1])[l]) for l, a in w[1])
        return t in s.means(K, G, own, w)
    def wider(s, a, b): return not isinstance(a, str) and not isinstance(b, str) and a[0] == b[0] == '{}' and set(b[1]) <= set(a[1])
    def self(s, K, G, S, own):
        """Sig.Self, with own i = the i-th constant after K"""
        types, fields, rest = S
        outs = [{l: ('=', C(own + i)) for i, l in enumerate(types)}]
        for l, a in fields: outs = [{**d, l: t} for d in outs for t in s.means(K, G, lambda i: C(own + i), a)]
        return {rec(d, None if rest is None else own + len(types)) for d in outs}
    def match(s, K, G, S, t):
        """Sig.Match: the abstract types, and last the rest as (dict, tail); or None"""
        types, fields, rest = S
        if isinstance(t, str) or t[0] != '{}': return None
        d = dict(t[1]); own = []
        for l in types:
            if l not in d or isinstance(d[l], str) or d[l][0] != '=': return None
            own.append(d[l][1])
        for l, a in fields:
            if l not in d or not s.fits(K, G, lambda i: own[i], a, d[l]): return None
        if rest is not None:
            left = {l: a for l, a in d.items() if l not in labels(S)}
            if WRONG == 'clash': left = {l: a for l, a in left.items() if l not in rest}
            if WRONG == 'inexact' and left: left.pop(max(left))
            if set(left) & rest or t[2] is not None and not (labels(S) | rest | set(left)) <= K[t[2]]: return None
            own.append((left, t[2]))
        return own
    def pure(s, K, G, e): return {t for ns, t in s.types(K, G, e) if small(t, len(K))}
    def types(s, K, G, e):
        key = (K, G, e); r = s.memo.get(key)
        if r is None:
            s.n += 1
            if s.n > s.steps: raise TooBig
            r = frozenset(s.go(K, G, e)); s.memo[key] = r
        return r
    def cap(s, out):
        if len(out) > s.limit: raise TooBig
    def body(s, K, en):
        """the results of a functor for arguments of abstract types"""
        _, S, e, G = en; sg = getsig(S); K2 = K + kinds(sg)
        return {o for p in s.self(K, G, sg, len(K)) for o in s.types(K2, (('mono', p),) + G, e)}
    def go(s, K, G, e):
        out = set(); no = ()
        if e in (I, B): return {(no, e)}
        k = e[0]
        if k == 'x': return {(no, t) for t in s.values(K, G[e[1]])} if e[1] < len(G) else set()
        if k == 'lam':
            for a in s.universe(K):
                out.update((no, arr(a, b)) for b in s.pure(K, (('mono', a),) + G, e[1])); s.cap(out)
            return out
        if k == 'app':
            args = s.pure(K, G, e[2])
            return {(no, f[2]) for f in s.pure(K, G, e[1]) if not isinstance(f, str) and f[0] == '->' and f[1] in args} if args else set()
        if k == 'emp': return {(no, rec({}))}
        if k == 'ext':
            for r in s.pure(K, G, e[1]):
                if isinstance(r, str) or r[0] != '{}' or e[2] in dict(r[1]) and WRONG != 'replace' or r[2] is not None and e[2] not in K[r[2]]: continue
                out.update((no, rec({**dict(r[1]), e[2]: a}, r[2])) for a in s.pure(K, G, e[3])); s.cap(out)
            return out
        if k in ('drop', 'dot'):
            for r in s.pure(K, G, e[1]):
                if isinstance(r, str) or r[0] != '{}' or e[2] not in dict(r[1]): continue
                d = dict(r[1]); a = d.pop(e[2]); out.add((no, a if k == 'dot' else rec(d, r[2])))
            return out
        if k == 'typ': return {(no, ('=', a)) for a in s.means(K, G, lambda i: rec({}), e[1])}
        if k == 'seal':
            sg = getsig(e[2])
            if any(s.match(K, G, sg, t) is not None for t in s.pure(K, G, e[1])): return {(kinds(sg), t) for t in s.self(K, G, sg, len(K))}
            return out
        if k == 'let':
            if is_value(e[1]): return s.types(K, (('poly', e[1], G),) + G, e[2]) if s.types(K, G, e[1]) else out
            for ms, a in s.types(K, G, e[1]):
                out.update((ms + ns, t) for ns, t in s.types(K + ms, (('mono', a),) + G, e[2])); s.cap(out)
            return out
        if k == 'letF':
            en = ('fct', e[1], e[2], G); return s.types(K, (en,) + G, e[3]) if s.body(K, en) else out
        if k == 'appF':
            en = G[e[1]] if e[1] < len(G) else ('mono', I)
            if en[0] != 'fct': return out
            sg = getsig(en[1]); m = len(kinds(sg)); n = len(K); res = None
            for a in s.pure(K, G, e[2]):
                own = s.match(K, en[3], sg, a)
                if own is None: continue
                if res is None: res = s.body(K, en)
                f = lambda i: C(i) if i < n else own[i - n] if i < n + m else C(i - m)
                g = lambda i: ({}, i) if i < n else own[i - n] if i < n + m else ({}, i - m)
                out.update((ns, tmap(b, f, g)) for ns, b in res); s.cap(out)
            return out

# ---------------------------------------------------------------- inference
class Fail(Exception): pass
class Un:    # unknown type or rest: lev = how many constants it may mention, dep = how many lets it is in
    __slots__ = ('ref', 'lev', 'dep', 'lacks')
    def __init__(s, lev, dep, lacks=None): s.ref = None; s.lev = lev; s.dep = dep; s.lacks = lacks
# types as above, but fields are dicts and a tail is None, a number or an unknown, whose ref is (dict, tail)
class Infer:
    def __init__(s): s.dep = 0; s.guess = []
    def norm(s, t):
        while isinstance(t, Un) and t.ref is not None: t = t.ref
        if isinstance(t, tuple) and t[0] == '{}':
            d, r = dict(t[1]), t[2]
            while isinstance(r, Un) and r.ref is not None: d.update(r.ref[0]); r = r.ref[1]
            return ('{}', d, r)
        return t
    def adjust(s, v, t):
        t = s.norm(t)
        if t is v: raise Fail('occurs')
        if isinstance(t, Un): t.lev = min(t.lev, v.lev); t.dep = min(t.dep, v.dep)
        elif isinstance(t, str): pass
        elif t[0] == 'c':
            if t[1] >= v.lev: raise Fail('scope')
        elif t[0] == '{}':
            for a in t[1].values(): s.adjust(v, a)
            if t[2] is v: raise Fail('occurs')
            if isinstance(t[2], Un): t[2].lev = min(t[2].lev, v.lev); t[2].dep = min(t[2].dep, v.dep)
            elif t[2] is not None and t[2] >= v.lev: raise Fail('scope')
        else:
            for a in t[1:]: s.adjust(v, a)
    def lack(s, K, d, tail, ls):
        if set(d) & ls: raise Fail('lacks')
        while isinstance(tail, Un) and tail.ref is not None:
            if set(tail.ref[0]) & ls: raise Fail('lacks')
            tail = tail.ref[1]
        if isinstance(tail, Un): tail.lacks = tail.lacks | ls
        elif tail is not None and not ls <= K[tail]: raise Fail('lacks')
    def bind(s, K, r, d, tail):
        _, d, tail = s.norm(('{}', d, tail))
        if tail is r:
            if d: raise Fail('occurs')
            return
        s.lack(K, d, tail, r.lacks); s.adjust(r, ('{}', d, tail)); r.ref = (d, tail)
    def unify(s, K, a, b):
        a, b = s.norm(a), s.norm(b)
        if a is b: return
        if isinstance(b, Un): a, b = b, a
        if isinstance(a, Un): s.adjust(a, b); a.ref = b; return
        if isinstance(a, str) or isinstance(b, str) or a[0] == 'c' or b[0] == 'c':
            if a != b: raise Fail('mismatch')
            return
        if a[0] != b[0]: raise Fail('mismatch')
        if a[0] != '{}':
            for x, y in zip(a[1:], b[1:]): s.unify(K, x, y)
            return
        for l in set(a[1]) & set(b[1]): s.unify(K, a[1][l], b[1][l])
        a, b = s.norm(a), s.norm(b)
        if set(a[1]) & set(b[1]) and any(s.norm(a[1][l]) is not s.norm(b[1][l]) and not s.same(a[1][l], b[1][l]) for l in set(a[1]) & set(b[1])): return s.unify(K, a, b)
        oa = {l: x for l, x in a[1].items() if l not in b[1]}; ob = {l: x for l, x in b[1].items() if l not in a[1]}
        ra, rb = a[2], b[2]
        if ra is rb or not isinstance(ra, Un) and ra == rb:
            if oa or ob: raise Fail('fields')
        elif isinstance(ra, Un) and isinstance(rb, Un):
            n = Un(min(ra.lev, rb.lev), min(ra.dep, rb.dep), ra.lacks | rb.lacks | set(oa) | set(ob))
            s.bind(K, ra, ob, n); s.bind(K, rb, oa, n)
        elif isinstance(ra, Un):
            if oa: raise Fail('fields')
            s.bind(K, ra, ob, rb)
        elif isinstance(rb, Un):
            if ob: raise Fail('fields')
            s.bind(K, rb, oa, ra)
        else: raise Fail('rests')
    def same(s, a, b):
        a, b = s.norm(a), s.norm(b)
        if isinstance(a, Un) or isinstance(b, Un): return a is b
        if isinstance(a, str) or isinstance(b, str) or a[0] == 'c' or b[0] == 'c': return a == b
        if a[0] != b[0]: return False
        if a[0] == '{}': return set(a[1]) == set(b[1]) and (a[2] is b[2] or a[2] == b[2]) and all(s.same(a[1][l], b[1][l]) for l in a[1])
        return all(s.same(x, y) for x, y in zip(a[1:], b[1:]))
    def u(s, K): return Un(len(K), s.dep)
    def r(s, K, ls): return Un(len(K), s.dep, frozenset(ls))
    def rebuild(s, t, un, con, tail):
        t = s.norm(t)
        if isinstance(t, Un): return un(t)
        if isinstance(t, str): return t
        if t[0] == 'c': return con(t[1])
        if t[0] == '{}':
            d = {l: s.rebuild(a, un, con, tail) for l, a in t[1].items()}; r = t[2]
            if isinstance(r, Un): r = un(r)
            elif r is not None: e, r = tail(r); d = {**e, **d}
            return ('{}', d, r)
        return (t[0],) + tuple(s.rebuild(a, un, con, tail) for a in t[1:])
    def instance(s, K, t, q, n0, m, own):
        """an instance at K of a type made with n0 constants in scope and m parameters: own fills in the parameters"""
        mp = {}; n = len(K)
        def un(v):
            if v not in q: return v
            if v not in mp: mp[v] = Un(n + (0 if WRONG == 'early' else max(0, v.lev - n0 - m)), s.dep, v.lacks)
            return mp[v]
        return s.rebuild(t, un, lambda i: C(i) if i < n0 else own[i - n0] if i < n0 + m else C(i - n0 - m + n),
            lambda i: ({}, i) if i < n0 else own[i - n0] if i < n0 + m else ({}, i - n0 - m + n))
    def generic(s, t):
        q = set()
        def un(v):
            if v.dep > s.dep: q.add(v)
            return v
        s.rebuild(t, un, C, lambda i: ({}, i)); return q
    # entries: ('mono',t) | ('poly',t,q,n0) | ('fct',S,Γ,ns,t,q,n0)      q: the unknowns to be chosen at each use
    def value(s, K, G, x):
        if x >= len(G) or G[x][0] == 'fct': raise Fail('name')
        en = G[x]; return en[1] if en[0] == 'mono' else s.instance(K, en[1], en[2], en[3], 0, [])
    def means(s, K, G, own, w):
        if isinstance(w, str): return w
        if w[0] == 'own': return own[w[1]]
        if w[0] == 'path':
            t = s.value(K, G, w[1])
            for l in w[2]: a = s.u(K); s.unify(K, t, ('{}', {l: a}, s.r(K, {l}))); t = a
            a = s.u(K); s.unify(K, t, ('=', a)); return a
        if w[0] == '{}': return ('{}', {l: s.means(K, G, own, a) for l, a in w[1]}, None)
        return (w[0],) + tuple(s.means(K, G, own, a) for a in w[1:])
    def fits(s, K, G, own, w, t):
        if not isinstance(w, str) and w[0] == '->':
            b = s.u(K); s.unify(K, t, ('->', s.means(K, G, own, w[1]), b)); s.fits(K, G, own, w[2], b)
        elif not isinstance(w, str) and w[0] == '{}': s.fields(K, G, own, w[1], t, {})
        else: s.unify(K, t, s.means(K, G, own, w))
    def fields(s, K, G, own, fs, t, more, lacks=frozenset()):
        d = {l: s.u(K) for l, _ in fs}; r = s.r(K, set(d) | set(more) | lacks); s.unify(K, t, ('{}', {**d, **more}, r))
        for l, a in fs: s.fits(K, G, own, a, d[l])
        return r
    def match(s, K, G, S, t):
        types, fs, rest = S; own = [s.u(K) for _ in types]
        r = s.fields(K, G, own, fs, t, {l: ('=', own[i]) for i, l in enumerate(types)}, rest or frozenset())
        if rest is None: return own
        return own + [({}, r)]
    def self(s, K, G, S, n):
        types, fs, rest = S; own = [C(n + i) for i in range(len(types))]
        return ('{}', {**{l: ('=', own[i]) for i, l in enumerate(types)}, **{l: s.means(K, G, own, a) for l, a in fs}}, None if rest is None else n + len(types))
    def pure(s, K, G, e):
        ns, t = s.ty(K, G, e); a = s.u(K); s.unify(K + ns, a, t); return a
    def ty(s, K, G, e):
        if e in (I, B): return (), e
        k = e[0]
        if k == 'x': return (), s.value(K, G, e[1])
        if k == 'lam': a = s.u(K); s.guess.append(a); return (), ('->', a, s.pure(K, (('mono', a),) + G, e[1]))
        if k == 'app':
            f = s.pure(K, G, e[1]); a = s.pure(K, G, e[2]); b = s.u(K); s.unify(K, f, ('->', a, b)); return (), b
        if k == 'emp': return (), ('{}', {}, None)
        if k == 'ext':
            t = s.pure(K, G, e[1]); a = s.pure(K, G, e[3]); r = s.r(K, {e[2]}); s.unify(K, t, ('{}', {}, r)); return (), ('{}', {e[2]: a}, r)
        if k in ('drop', 'dot'):
            t = s.pure(K, G, e[1]); a = s.u(K); r = s.r(K, {e[2]}); s.unify(K, t, ('{}', {e[2]: a}, r)); return (), a if k == 'dot' else ('{}', {}, r)
        if k == 'typ': return (), ('=', s.means(K, G, [('{}', {}, None)] * 9, e[1]))
        if k == 'seal':
            sg = getsig(e[2]); s.match(K, G, sg, s.pure(K, G, e[1])); return kinds(sg), s.self(K, G, sg, len(K))
        if k == 'let':
            s.dep += 1; ns, t = s.ty(K, G, e[1]); s.dep -= 1
            if is_value(e[1]): return s.ty(K, (('poly', t, s.generic(t), len(K)),) + G, e[2])
            s.lower(t)
            ms, a = s.ty(K + ns, (('mono', t),) + G, e[2]); return ns + ms, a
        if k == 'letF':
            sg = getsig(e[1]); s.dep += 1; p = s.self(K, G, sg, len(K))
            ns, t = s.ty(K + kinds(sg), (('mono', p),) + G, e[2]); s.dep -= 1
            return s.ty(K, (('fct', sg, G, ns, t, s.generic(t), len(K)),) + G, e[3])
        if k == 'appF':
            if e[1] >= len(G) or G[e[1]][0] != 'fct': raise Fail('name')
            _, sg, G1, ns, t, q, n0 = G[e[1]]; own = s.match(K, G1, sg, s.pure(K, G, e[2]))
            return ns, s.instance(K, t, q, n0, len(kinds(sg)), own)
    def lower(s, t):
        """not generalised"""
        def un(v): v.dep = min(v.dep, s.dep); return v
        s.rebuild(t, un, C, lambda i: ({}, i))

def ground(I_, t):
    """int for an unknown type, nothing for an unknown rest"""
    t = I_.norm(t)
    if isinstance(t, Un): return I
    if isinstance(t, str) or t[0] == 'c': return t
    if t[0] == '{}': return rec({l: ground(I_, a) for l, a in t[1].items()}, None if isinstance(t[2], Un) else t[2])
    return (t[0],) + tuple(ground(I_, a) for a in t[1:])
def instance_of(I_, K, t, g):
    m = {}
    def go(t, g):
        t = I_.norm(t)
        if isinstance(t, Un):
            if t in m: return m[t] == g
            m[t] = g; return small(g, t.lev)
        if isinstance(t, str) or isinstance(g, str) or t[0] == 'c' or g[0] == 'c': return t == g
        if t[0] != g[0]: return False
        if t[0] != '{}': return all(go(x, y) for x, y in zip(t[1:], g[1:]))
        d = dict(g[1]); left = {l: a for l, a in d.items() if l not in t[1]}; r = t[2]
        if not set(t[1]) <= set(d) or not all(go(a, d[l]) for l, a in t[1].items()): return False
        if not isinstance(r, Un): return not left and r == g[2]
        w = rec(left, g[2])
        if r in m: return m[r] == w
        m[r] = w; return not set(left) & r.lacks and small(w, r.lev) and (g[2] is None or r.lacks | set(left) <= K[g[2]])
    return go(t, g)
def showi(I_, t, nm=None):
    nm = {} if nm is None else nm; t = I_.norm(t); f = lambda v: nm.setdefault(v, f"'{chr(97 + len(nm) % 26)}")
    if isinstance(t, Un): return f"{f(t)}<{t.lev}"
    if isinstance(t, str): return t
    if t[0] == 'c': return f"@{t[1]}"
    if t[0] == '->': return f"({showi(I_, t[1], nm)} -> {showi(I_, t[2], nm)})"
    if t[0] == '=': return f"[={showi(I_, t[1], nm)}]"
    return '{' + '; '.join([f"{l}:{showi(I_, a, nm)}" for l, a in sorted(t[1].items())] + ([] if t[2] is None else ['...' + (f(t[2]) if isinstance(t[2], Un) else f"@{t[2]}")])) + '}'

def uses(e, *ks): return isinstance(e, tuple) and (e[:1] in [(k,) for k in ks] or any(uses(x, *ks) for x in e))
def check(D, e):
    i = Infer(); err = None
    try: ns, t = i.ty((), (), e)
    except Fail as x: err = str(x)
    D.memo.clear(); D.n = 0
    try: g = D.types((), (), e)
    except TooBig: return 'skipped'
    if err: return ('fails', err, show(min((t for _, t in g), key=lambda z: len(show(z))))) if g else None
    miss = [z for ms, z in g if ms != ns or not instance_of(i, ns, t, z)]
    if miss: return ('misses', showi(i, t), show(min(miss, key=lambda z: len(show(z)))))
    # soundness: tell the brute force the types of the parameters. For polymorphic values and functors one parameter has several types: skip.
    if not uses(e, 'letF') and not (uses(e, 'let') and uses(e, 'lam')):
        try:
            if (ns, ground(i, t)) not in Decl([ground(i, a) for a in i.guess]).types((), (), e): return ('unsound', showi(i, t), show(ground(i, t)))
        except TooBig: pass
    if not g: return None
    return 'functor' if uses(e, 'appF') else 'sealed' if uses(e, 'seal') else 'rest' if '...' in showi(i, t) else 'other'

# ---------------------------------------------------------------- programs
X = lambda i: ('x', i)
ID = ('lam', X(0)); IDID = ('app', ID, ID)
def R(**d):
    e = ('emp',)
    for l, a in d.items(): e = ('ext', e, l, a)
    return e
MOD = R(t=('typ', I), v=I)
def gen(rnd, G, size):
    """G: for each name 'v' or 'f'"""
    vs = [i for i, k in enumerate(G) if k == 'v']; fs = [i for i, k in enumerate(G) if k == 'f']; L = 'abtv'
    if size <= 1:
        r = rnd.random()
        if vs and r < .72: return X(rnd.choice(vs[:4]))
        return rnd.choice([I, I, B, ('emp',), MOD, R(a=I), R(t=('typ', I), v=I, a=B), ID, IDID, ('typ', I)] + ([('typ', ('path', rnd.choice(vs), ('t',)))] if vs else []))
    def split(m): c = rnd.randint(1, max(1, m - 1)); return c, max(1, m - c)
    def S(): return ('at', rnd.choice(vs), 't') if vs and rnd.random() < .15 else rnd.choice(list(SIGS))
    if vs and size >= 3 and rnd.random() < .08:    # a function checked against a written type that takes a record
        S, l = rnd.choice([('{a:{b}->int}', 'a'), ('{b:int->{a}}', 'b')]); return ('dot', ('seal', R(**{l: X(rnd.choice(vs[:4]))}), S), l)
    k = rnd.choice(['lam', 'lam', 'app', 'app', 'ext', 'ext', 'drop', 'dot', 'dot', 'dot', 'seal', 'seal', 'let', 'let', 'letF', 'letF'] + ['appF'] * (4 if fs else 0))
    if k == 'lam': return (k, gen(rnd, ('v',) + G, size - 1))
    if k == 'app': a, b = split(size - 1); return (k, gen(rnd, G, a), gen(rnd, G, b))
    if k == 'ext': a, b = split(size - 1); return (k, gen(rnd, G, a), rnd.choice(L), gen(rnd, G, b))
    if k in ('drop', 'dot'): return (k, gen(rnd, G, size - 1), rnd.choice(L))
    if k == 'seal': return (k, gen(rnd, G, size - 1), S())
    if k == 'let': a, b = split(size - 1); return (k, gen(rnd, G, a), gen(rnd, ('v',) + G, b))
    if k == 'letF': a, b = split(size - 1); return (k, S(), gen(rnd, ('v',) + G, a), gen(rnd, ('f',) + G, b))
    return (k, rnd.choice(fs), gen(rnd, G, size - 1))
def focus(rnd, size):
    """a functor that makes a type and has an open component, used twice"""
    S, S2 = rnd.choice(['{}', '{t;v}', '{t;v;...}', '{...}']), rnd.choice(['{t;v}', '{t;v;u}', '{t;v;...}'])
    arg = MOD if rnd.random() < .6 else ('seal', MOD, '{t;v}')
    inner = ('let', ('seal', X(0) if S[1:2] == 't' else MOD, S2), R(a=X(0), b=rnd.choice([IDID, IDID, ('app', ID, ('lam', gen(rnd, ('v', 'v', 'v'), 2)))])))
    if rnd.random() < .3: inner = ('let', IDID, ('let', ('seal', MOD, S2), R(a=X(0), b=X(1))))
    app = lambda f, e: ('app', e, ('lam', X(0))) and ('appF', f, e)
    rest = gen(rnd, ('v', 'v', 'f'), rnd.randint(1, size))
    use = rnd.choice([rest, ('app', ('dot', X(0), 'b'), ('dot', ('dot', X(0), 'a'), 'v')), ('app', ('dot', X(1), 'b'), ('dot', ('dot', X(rnd.randrange(2)), 'a'), 'v')),
        R(a=('app', ('dot', X(0), 'b'), ('dot', ('dot', X(rnd.randrange(2)), 'a'), 'v')), b=('app', ('dot', X(1), 'b'), rnd.choice([I, rest])))])
    e = ('letF', S, inner, ('let', app(0, arg), ('let', app(1, arg), use)))
    return ('lam', e) if rnd.random() < .2 else e
db = lambda use: ('letF', '{}', ('let', ('seal', MOD, '{t;v}'), R(a=X(0), b=IDID)), ('let', ('appF', 0, ('emp',)), ('let', ('appF', 1, ('emp',)), use)))
KNOWN = [   # (program, typable?)
  ('Dreyer, Blume (c)', db(('app', ('dot', X(0), 'b'), ('dot', ('dot', X(0), 'a'), 'v'))), True),
  ('the same twice', db(R(a=('app', ('dot', X(0), 'b'), ('dot', ('dot', X(0), 'a'), 'v')), b=('app', ('dot', X(1), 'b'), I))), True),
  ('two types for one f', db(R(a=('app', ('dot', X(0), 'b'), ('dot', ('dot', X(0), 'a'), 'v')), b=('app', ('dot', X(0), 'b'), I))), False),
  ('types of two calls differ', db(('app', ('dot', X(0), 'b'), ('dot', ('dot', X(1), 'a'), 'v'))), True),   # C' is made later, so its f may use C.t
  ('... and not backwards', db(('app', ('dot', X(1), 'b'), ('dot', ('dot', X(0), 'a'), 'v'))), False),
  ('f before the type', ('let', IDID, ('let', ('seal', MOD, '{t;v}'), ('app', X(1), ('dot', X(0), 'v')))), False),
  ('program 1', ('lam', R(a=('app', ('lam', ('dot', ('seal', R(a=X(0)), '{a:{b}->int}'), 'a')), X(0)), b=X(0))), True),
  ('middleware', ('lam', ('ext', ('drop', X(0), 'a'), 'a', ('dot', X(0), 'a'))), True),
  ('rest through a functor', ('letF', '{t;v;...}', X(0), ('lam', ('dot', ('appF', 1, X(0)), 'b'))), True),
]
def main():
    global WRONG
    ap = argparse.ArgumentParser()
    ap.add_argument('--time', type=int, default=300); ap.add_argument('--size', type=int, default=8); ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--show', type=int, default=6); ap.add_argument('--big', action='store_true'); ap.add_argument('--focus', action='store_true')
    ap.add_argument('--known', action='store_true'); ap.add_argument('--wrong', choices=list(MISTAKES)); a = ap.parse_args(); WRONG = a.wrong; D = Decl(big=a.big)
    if a.known:
        for name, e, want in KNOWN:
            r = check(D, e); print('ok ' if (r is not None and isinstance(r, str) and r != 'skipped') == want and not isinstance(r, tuple) else 'BAD', f"{name:28}", r)
        return
    end = time.time() + a.time; rnd = random.Random(a.seed); seen = set(); found = []; n = {}
    while time.time() < end and len(seen) < 6000000:
        e = focus(rnd, a.size) if a.focus else gen(rnd, (), rnd.randint(2, a.size)); h = hash(e)
        if h in seen: continue
        seen.add(h); r = check(D, e)
        if isinstance(r, tuple): found.append((len(pp(e)), pp(e), r))
        elif r: n[r] = n.get(r, 0) + 1
    found.sort(); print(f"{len(seen)} programs; typable: {sum(v for k, v in n.items() if k != 'skipped') + len(found)} {n}; {len(found)} counterexamples")
    for _, p, (k, t, m) in found[:a.show]: print(f"  {p}\n      inferred: {t}\n      but also: {m}   [{k}]")
if __name__ == '__main__': main()
