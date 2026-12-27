#!/usr/bin/env python3
"""Do principal types survive polymorphic fields and type constructors?   (docs/inference-parity.md)

A small language: functions, records, `let`, functors with a name. Signatures may ask for polymorphic values (`id : 'a => a -> a`) and hide type
constructors (`type t a`). Rests hold every field that is left over, also these.

There is no inference here. `Decl.types` finds all types of a program by brute force, guessing parameter types from a finite set. If a program has a
best type, its types are closed under overlays (`docs/inference-paper.md`, 5.1): where types differ, any other type may stand. `check` overlays all
types, puts something else where they differ, and asks whether this is a type of the program again. If not, there is no best type.

--rule poly   a field that holds a value has its most general type (the proposed rule)
--rule free   it has that type or any instance of it, as in 1ML
--rule loose  the proposed rule, but a rest may leave a field out: a deliberate mistake, which the search should notice
"""
import argparse, itertools, random, time

I, B = 'int', 'bool'
# types: int bool ('c',i) ('k',i,t) ('v',i) ('->',a,b) ('=',t) ('{}',((l,f),..),tail)     fields f: a type, ('all',n,t) or ('tc',t)
# ('c',i): abstract type; ('k',i,t): abstract constructor applied; ('v',i): variable of 'all'; ('v',-1): of 'tc'; tail: None or i, an abstract rest
def rec(d, tail=None): return ('{}', tuple(sorted(d.items(), key=lambda p: p[0])), tail)
def arr(a, b): return ('->', a, b)
def isrow(x): return isinstance(x, tuple) and x[0] == 'row'
def tmap(t, f):
    """f gives a replacement, or None to go on"""
    r = f(t)
    if r is not None: return r
    if isinstance(t, str) or t[0] in ('c', 'v'): return t
    if t[0] == 'k': return ('k', t[1], tmap(t[2], f))
    if t[0] == '{}': return ('{}', tuple((l, tmap(a, f)) for l, a in t[1]), t[2])
    if t[0] == 'all': return ('all', t[1], tmap(t[2], f))
    return (t[0],) + tuple(tmap(a, f) for a in t[1:])
W = ('v', -1)     # the variable of 'tc'
def inst(t, s): return tmap(t, lambda u: s[u[1]] if u[0] == 'v' and u[1] >= 0 else None)
def tcapp(b, t): return tmap(b, lambda u: t if u == W else None)
def fill(t, own):
    """own: constant -> ('ty', t) | ('tc', body) | ('row', fields, tail)"""
    def f(u):
        if u[0] == 'c' and u[1] in own: return own[u[1]][1]
        if u[0] == 'k' and u[1] in own: return tcapp(own[u[1]][1], fill(u[2], own))
        if u[0] == '{}' and u[2] in own:
            _, fs, tl = own[u[2]]
            return rec({**dict(fs), **{l: fill(a, own) for l, a in u[1]}}, tl)
        return None
    return tmap(t, f)
def show(t):
    if isinstance(t, str): return t
    k = t[0]
    if k == 'c': return f"@{t[1]}"
    if k == 'v': return 'a' if t == W else f"'{'abcdefgh'[t[1] % 8]}"
    if k == 'k': return f"@{t[1]}({show(t[2])})"
    if k == '->': return f"({show(t[1])} -> {show(t[2])})"
    if k == '=': return f"[= {show(t[1])}]"
    if k == 'all': return f"!{show(t[2])}"
    if k == 'tc': return f"[= \\a. {show(t[1])}]"
    if k == '{}': return '{' + '; '.join([f"{l}: {show(a)}" for l, a in t[1]] + ([] if t[2] is None else [f"..@{t[2]}"])) + '}'
    return str(t)
CON = False       # --con: records with type constructors count as small, so unannotated functions take them
def is_large(t):
    if isinstance(t, str): return False
    if t[0] == 'tc': return not CON
    if t[0] == 'all': return True
    if t[0] == '{}': return t[2] is not None or any(is_large(a) for _, a in t[1])
    return any(is_large(a) for a in t[1:] if isinstance(a, tuple))

BASE = [I, B]
UNIV = BASE + [arr(I, I), arr(B, B), arr(I, B), rec({}), rec({'a': I}), rec({'a': B}), rec({'a': I, 'b': I}), rec({'id': arr(I, I)}), rec({'id': arr(B, B)}), rec({'id': arr(I, I), 'a': I}),
               arr(rec({'a': I}), I), arr(arr(I, I), I), arr(rec({'id': arr(I, I)}), I)]
TCS = [('tc', I), ('tc', W), ('tc', rec({'v': W}))]

# signatures: abstract types {name: arity}, fields, rest or None (labels it lacks).  written types: ('o',i) own type, ('ok',i,t) applied, ('v',0) in ('all',1,_)
a0 = ('v', 0)
SMALL_IDS = {arr(I, I), arr(B, B), arr(I, rec({'v': I})), I, B}      # rule free: instances to try
SIGS = {
  '{id poly}': ((), {'id': ('all', 1, arr(a0, a0))}, None),
  '{...}': ((), {}, ()), '{a;...}': ((), {'a': I}, ()), '{a;...\\b}': ((), {'a': I}, ('b',)), '{id poly;...}': ((), {'id': ('all', 1, arr(a0, a0))}, ()),
  '{id int;...}': ((), {'id': arr(I, I)}, ()),
  '{type t a;mk;un}': ((('t', 1),), {'mk': ('all', 1, arr(a0, ('ok', 0, a0))), 'un': ('all', 1, arr(('ok', 0, a0), a0))}, None),
  '{type t a;mk;...}': ((('t', 1),), {'mk': ('all', 1, arr(a0, ('ok', 0, a0)))}, ()),
  '{type t a;id:t int->t int}': ((('t', 1),), {'id': arr(('ok', 0, I), ('ok', 0, I))}, None),
  '{type t a;...}': ((('t', 1),), {}, ()),
}
def written(w, own): return tmap(w, lambda u: own[u[1]] if u[0] == 'o' else (own[u[1]](written(u[2], own)) if u[0] == 'ok' else None))

# expressions: int bool ('x',i) ('lam',e) ('app',f,e) ('rec',((l,e),..)) ('inc',e,l,e2) ('drop',e,l) ('dot',e,l) ('tc',j) ('let',e,e2)
# ('letF',S,e,e2) ('appF',i,e) ('rfun',i): fun (Y : {...X}) => 1, for the functor parameter X = x_i      env entries: ('t',type) ('val',e,env) ('F',S,e,env)
def is_value(e):
    if e in BASE or e[0] in ('x', 'lam', 'tc', 'rfun'): return True
    if e[0] == 'rec': return all(is_value(a) for _, a in e[1])
    if e[0] == 'inc': return is_value(e[1]) and is_value(e[3])
    return e[0] in ('drop', 'dot') and is_value(e[1])
def pp(e, n=0):
    v = lambda i: 'xyzuvwpqrst'[(n - 1 - i) % 11]
    if e in BASE: return {I: '1', B: 'true'}[e]
    k = e[0]
    if k == 'x': return v(e[1])
    if k == 'lam': return f"(fun {'xyzuvwpqrst'[n % 11]} => {pp(e[1], n + 1)})"
    if k == 'app': return f"({pp(e[1], n)} {pp(e[2], n)})"
    if k == 'rec': return '{' + '; '.join(f"{l} = {pp(a, n)}" for l, a in e[1]) + '}'
    if k == 'inc': return f"{{include {pp(e[1], n)}; {e[2]} = {pp(e[3], n)}}}"
    if k == 'drop': return f"{{include {pp(e[1], n)} without {e[2]}}}"
    if k == 'dot': return f"{pp(e[1], n)}.{e[2]}"
    if k == 'tc': return ['type a => int', 'type a => a', 'type a => {v : a}'][e[1]]
    if k == 'rfun': return f"(fun (_ : {{...{v(e[1])}}}) => 1)"
    if k == 'let': return f"let {'xyzuvwpqrst'[n % 11]} = {pp(e[1], n)} in {pp(e[2], n + 1)}"
    if k == 'letF': return f"let {'xyzuvwpqrst'[n % 11]} ({'xyzuvwpqrst'[n % 11]}' : {e[1]}) = {pp(e[2], n + 1)} in {pp(e[3], n + 1)}"
    if k == 'appF': return f"({v(e[1])} {pp(e[2], n)})"

class TooBig(Exception): pass

def overlay(ts):
    """least general generalisation of a list of types: (pattern with ('fam',j), families)"""
    fams = {}
    def go(us):
        if all(u == us[0] for u in us): return us[0]
        if all(isinstance(u, tuple) for u in us) and all(u[0] == us[0][0] for u in us):
            k = us[0][0]
            if k in ('->', '='): return (k,) + tuple(go([u[j] for u in us]) for j in range(1, len(us[0])))
            if k == 'tc' : return ('tc', go([u[1] for u in us]))
            if k == 'all' and all(u[1] == us[0][1] for u in us): return ('all', us[0][1], go([u[2] for u in us]))
            if k == 'k' and all(u[1] == us[0][1] for u in us): return ('k', us[0][1], go([u[2] for u in us]))
            if k == '{}':
                common = [l for l, _ in us[0][1] if all(l in dict(u[1]) for u in us)]
                left = [(tuple((l, a) for l, a in u[1] if l not in common), u[2]) for u in us]
                fs = tuple((l, go([dict(u[1])[l] for u in us])) for l in common)
                if all(x == left[0] for x in left): return ('{}', tuple(sorted(fs + left[0][0], key=lambda p: p[0])), left[0][1])
                return ('{}', fs, ('fam', fams.setdefault(tuple(('row',) + x for x in left), len(fams))))
        return ('fam', fams.setdefault(tuple(us), len(fams)))
    p = go(list(ts))
    return p, list(fams)

class Decl:
    def __init__(self, rule, univ, limit=20000): self.rule, self.univ, self.n, self.limit = rule, univ, 0, limit
    def tick(self):
        self.n += 1
        if self.n > self.limit: raise TooBig()
    def types(self, e, env, k):
        """all types of e; k: number of abstract constants in scope"""
        self.tick()
        if e in BASE: return {e}
        t = e[0]
        if t == 'x':
            en = env[e[1]]
            if en[0] == 't': return {en[1]}
            return self.types(en[1], en[2], k) if en[0] == 'val' else set()
        if t == 'tc': return {TCS[e[1]]}
        if t == 'lam':
            out = set()
            for a in self.univ:
                for b in self.types(e[1], [('t', a)] + env, k): out |= {arr(a, s) for s in self.smalls(b)}
            return out
        if t == 'rfun':
            en = env[e[1]]
            if en[0] != 't' or isinstance(en[1], str) or en[1][0] != '{}' or en[1][2] is None: return set()
            return {arr(rec({}, en[1][2]), I)}
        if t == 'app':
            out = set(); fs = [f for f in self.types(e[1], env, k) if not isinstance(f, str) and f[0] == '->']
            if not fs: return out
            for a in self.types(e[2], env, k):
                for f in fs:
                    if f[2] in out: continue
                    if (self.matches(a, f[1]) if is_large(f[1]) else f[1] in self.smalls(a)): out.add(f[2])
            return out
        if t == 'rec':
            opts = [[(l, f) for f in self.fields(a, env, k)] for l, a in e[1]]; size = 1
            for o in opts: size *= len(o)
            self.n += size // 4; self.tick()
            return {rec(dict(c)) for c in itertools.product(*opts)} if all(opts) else set()
        if t == 'inc':
            out = set(); fs = self.fields(e[3], env, k)
            for r in self.types(e[1], env, k):
                if self.isrec(r) and e[2] not in dict(r[1]) and (r[2] is None or e[2] in self.lack.get(r[2], ())): out |= {rec({**dict(r[1]), e[2]: f}, r[2]) for f in fs}
            return out
        if t == 'drop': return {rec({l: a for l, a in r[1] if l != e[2]}, r[2]) for r in self.types(e[1], env, k) if self.isrec(r) and e[2] in dict(r[1])}
        if t == 'dot':
            out = set()
            for r in self.types(e[1], env, k):
                if self.isrec(r) and e[2] in dict(r[1]):
                    f = dict(r[1])[e[2]]
                    if f[0] == 'tc': out.add(f)
                    elif f[0] == 'all': out |= self.insts(f)
                    else: out.add(f)
            return out
        if t == 'let':
            if is_value(e[1]): return self.types(e[2], [('val', e[1], env)] + env, k) if self.types(e[1], env, k) else set()
            return set().union(*[self.types(e[2], [('t', a)] + env, k) for a in self.types(e[1], env, k)], set())
        if t == 'letF':
            if not self.body(e[1], e[2], env, k)[0]: return set()
            return self.types(e[3], [('F', e[1], e[2], env)] + env, k)
        if t == 'appF':
            en = env[e[1]]
            if en[0] != 'F': return set()
            out = set(); res, k0 = self.body(en[1], en[2], en[3], k)
            for a in self.types(e[2], env, k):
                own = self.match(SIGS[en[1]], a, k0)
                if own is not None: out |= {fill(b, own) for b in res}
                kr = k0 + len(SIGS[en[1]][0])
                if own is not None and self.rule == 'loose' and kr in own and own[kr][1]: out |= {fill(b, {**own, kr: ('row', own[kr][1][1:], own[kr][2])}) for b in res}
            return out
        raise ValueError(e)
    lack = {}
    def isrec(self, r): return not isinstance(r, str) and r[0] == '{}'
    def body(self, S, e, env, k):
        ts, fs, rest = SIGS[S]
        own = [(lambda a, i=i: ('k', k + i, a)) if ar else ('c', k + i) for i, (_, ar) in enumerate(ts)]
        d = {l: written(w, own) for l, w in fs.items()}
        for i, (l, ar) in enumerate(ts): d[l] = ('tc', ('k', k + i, W)) if ar else ('=', ('c', k + i))
        tail = None
        if rest is not None: tail = k + len(ts); self.lack = {**self.lack, tail: set(d) | set(rest)}
        return self.types(e, [('t', rec(d, tail))] + env, k + len(ts) + 1), k
    def match(self, sg, a, k):
        """own types for the constants from k, or None"""
        if not self.isrec(a): return None
        ts, fs, rest = sg; have = dict(a[1]); own = {}; ow = []
        for i, (l, ar) in enumerate(ts):
            f = have.get(l)
            if f is None or f[0] != ('tc' if ar else '='): return None
            own[k + i] = ('tc' if ar else 'ty', f[1]); ow.append((lambda u, b=f[1]: tcapp(b, u)) if ar else f[1])
        for l, w in fs.items():
            if l not in have or not self.fits(have[l], written(w, ow)): return None
        left = {l: f for l, f in have.items() if l not in fs and l not in [t for t, _ in ts]}
        if rest is not None:
            if set(left) & set(rest): return None
            own[k + len(ts)] = ('row', tuple(sorted(left.items(), key=lambda p: p[0])), a[2])
        return own
    def matches(self, a, r):
        """argument a for a parameter of the written type r, a record with fields as they are in a rest"""
        return self.isrec(a) and self.isrec(r) and r[2] is None and all(l in dict(a[1]) and self.fits(dict(a[1])[l], w) for l, w in r[1])
    def fits(self, f, w):
        """field f for the wanted w; w as large as it is"""
        if w[0] == 'tc' or f[0] == 'tc': return f == w
        if w[0] == 'all':
            sk = tmap(w[2], lambda u: ('c', -1 - u[1]) if u[0] == 'v' and u[1] >= 0 else None)
            return f[0] == 'all' and one_way(f[2], sk, {})
        return one_way(f[2], w, {}) if f[0] == 'all' else f == w
    def insts(self, f):
        self.n += len(self.univ) ** f[1] // 8; self.tick()
        return {inst(f[2], s) for s in itertools.product(self.small_univ, repeat=f[1])}
    @property
    def small_univ(self): return self.univ
    def smalls(self, t):
        """small readings: polymorphic fields are instantiated"""
        if not is_large(t): return {t}
        if t[0] == '{}' and t[2] is None:
            opts = []
            for l, f in t[1]:
                if f[0] == 'tc' and not CON: return set()
                if f[0] == 'tc': opts.append([(l, f)]); continue
                opts.append([(l, g) for g in (self.insts(f) if f[0] == 'all' else self.smalls(f))])
            size = 1
            for o in opts: size *= len(o)
            self.n += size // 8; self.tick()
            return {rec(dict(c)) for c in itertools.product(*opts)}
        return set()
    def fields(self, e, env, k):
        ts = self.types(e, env, k)
        if not ts or not is_value(e): return ts
        g = general(ts)
        if g is None: return ts
        return {g} if self.rule != 'free' else {g} | {t for t in ts if t in SMALL_IDS or len(ts) < 5}
def put(p, pick):
    if isinstance(p, str): return p
    if p[0] == 'fam': return pick[p[1]]
    if p[0] == '{}':
        d = {l: put(a, pick) for l, a in p[1]}; tl = p[2]
        if isinstance(tl, tuple): _, fs, tl = pick[tl[1]]; d = {**dict(fs), **d}
        return rec(d, tl)
    if p[0] in ('->', '=', 'tc'): return (p[0],) + tuple(put(a, pick) for a in p[1:])
    if p[0] in ('k', 'all'): return (p[0], p[1], put(p[2], pick))
    return p
def one_way(p, t, s):
    if not isinstance(p, str) and p[0] == 'v' and p[1] >= 0: return s.setdefault(p[1], t) == t
    if isinstance(p, str) or isinstance(t, str) or p[0] != t[0]: return p == t
    if p[0] in ('->', '='): return all(one_way(a, b, s) for a, b in zip(p[1:], t[1:]))
    if p[0] == 'k': return p[1] == t[1] and one_way(p[2], t[2], s)
    if p[0] == '{}': return p[2] == t[2] and [l for l, _ in p[1]] == [l for l, _ in t[1]] and all(one_way(a, b, s) for (_, a), (_, b) in zip(p[1], t[1]))
    return p == t
def general(ts):
    """the polymorphic type of a value, from all its types; None if it has one type only.  TooBig if it needs a row variable"""
    ts = [t for t in ts]
    if len(ts) < 2: return None
    p, fams = overlay(ts)
    for fam in fams:
        if isrow(fam[0]) or len(set(fam)) < 5: raise TooBig()     # not any type at all: a row, or something this model cannot say
    vs = {}
    def f(u): return ('v', vs.setdefault(u[1], len(vs))) if u[0] == 'fam' else None
    q = tmap(p, f)
    return ('all', len(vs), q)

def covers(t, u):
    """t can be used wherever u can: polymorphic fields are instantiated, in results and fields, and the other way round in arguments"""
    if t == u: return True
    if isinstance(t, str) or isinstance(u, str): return False
    if t[0] == 'all': return one_way(t[2], tmap(u[2], lambda x: ('c', -1 - x[1]) if x[0] == 'v' and x[1] >= 0 else None) if u[0] == 'all' else u, {})
    if t[0] == u[0] == '->': return covers(u[1], t[1]) and covers(t[2], u[2])
    if t[0] == u[0] == '{}': return t[2] == u[2] and [l for l, _ in t[1]] == [l for l, _ in u[1]] and all(covers(a, b) for (_, a), (_, b) in zip(t[1], u[1]))
    return False
def parts(t, out):
    """the small types in t, and records with fewer fields: parameter types that may be needed"""
    if isinstance(t, str) or t[0] == 'v': return
    if t[0] == '{}':
        for _, a in t[1]: parts(a, out)
        if len(t[1]) <= 4:
            for n in range(len(t[1]) + 1):
                for c in itertools.combinations(t[1], n): out.add(('{}', c, t[2]))
    elif t[0] == 'all': parts(t[2], out)
    else: [parts(a, out) for a in t[1:] if isinstance(a, tuple)]; out.add(t)

def check(e, rule, rng):
    """None, or (types, why there is no best one)"""
    ts = Decl(rule, UNIV).types(e, [], 0); n = len(ts)
    if n > 1 and any(is_large(t) for t in ts):
        if n > 400: raise TooBig()
        ts = {t for t in ts if not any(u != t and covers(u, t) and not covers(t, u) for u in ts)}
    if len(ts) < 2: return n, None
    tl = sorted(ts, key=repr); p, fams = overlay(tl)
    for fam in fams:
        if not isrow(fam[0]) and len({repr(f) for f in fam if is_large(f)}) + any(not is_large(f) for f in fam) > 1:
            return n, (tl, 'large or small: ' + ' / '.join(sorted({show(f) for f in fam})[:4]))
    for _ in range(12):
        pick = []
        for fam in fams:
            if isrow(fam[0]):
                m = rng.choice(fam); extra = (('zz', rng.choice(BASE)),) if rng.random() < .3 else ()
                pick.append(('row', m[1] + extra, m[2])); continue
            pick.append(rng.choice(fam) if is_large(fam[0]) or rng.random() < .5 else rng.choice(BASE + [rec({'a': I}), arr(I, I), arr(B, I)]))
        t = put(p, pick)
        if t in ts: continue
        extra = set(); parts(t, extra); extra = {u for u in extra if not is_large(u) and u[0] != 'tc'}; extra |= {w(u) for u in extra for w in (lambda u: rec({'id': u}), lambda u: rec({'a': u}), lambda u: rec({'b': u}), lambda u: arr(I, u))}
        try: ok = t in Decl(rule, UNIV + sorted(extra - set(UNIV), key=repr), 60000).types(e, [], 0)
        except TooBig: continue
        if not ok: return n, (tl, 'not a type: ' + show(t))
    return n, None

# ---------------------------------------------------------------- programs
def gen(rng, d, env):
    """env: kinds of names, 'v' value or 'F' functor or 'R' functor parameter with a rest"""
    n = len(env); names = [i for i, k in enumerate(env) if k != 'F']; funs = [i for i, k in enumerate(env) if k == 'F']; rs = [i for i, k in enumerate(env) if k == 'R']
    def leaf():
        c = rng.random()
        if names and c < .6: return ('x', rng.choice(names))
        return rng.choice([I, B, ('lam', ('x', 0)), ('lam', ('x', 0)), ('rec', (('id', ('lam', ('x', 0))),))])
    if d <= 0: return leaf()
    c = rng.random(); g = lambda e=env, dd=d - 1: gen(rng, dd, e)
    if c < .08: return leaf()
    if c < .18: return ('lam', g(['v'] + env))
    if c < .30: return ('app', g(), g())
    if c < .48:
        ls = rng.sample(['id', 'a', 'b', 'f', 'g', 't', 'mk', 'un'], rng.randint(1, 3)); out = []
        for l in ls:
            if l == 't': out.append((l, ('tc', rng.randrange(3))))
            elif l == 'mk': out.append((l, ('lam', rng.choice([I, ('x', 0), ('rec', (('v', ('x', 0)),))]))))
            elif l == 'un': out.append((l, ('lam', rng.choice([('x', 0), ('dot', ('x', 0), 'v')]))))
            else: out.append((l, g(dd=d - 2)))
        return ('rec', tuple(sorted(out, key=lambda p: p[0])))
    if c < .54: return ('inc', g(), rng.choice('ab'), g(dd=d - 2))
    if c < .57: return ('drop', g(), rng.choice(['a', 'id']))
    if c < .68: return ('dot', g(), rng.choice(['id', 'a', 'f', 'g', 'mk', 'un', 'b']))
    if c < .78: return ('let', g(), g(['v'] + env))
    if c < .90 or not funs:
        S = rng.choice(list(SIGS)); r = 'R' if SIGS[S][2] is not None else 'v'
        return ('letF', S, g([r] + env), g(['F'] + env))
    return ('appF', rng.choice(funs), g())
def fun_body(rng, S):
    """bodies that use the rest and the parameter in several ways"""
    rest = SIGS[S][2] is not None; fs = [('g', ('x', 0))]
    if rest and rng.random() < .8: fs.append(('f', ('rfun', 0)))
    for l in SIGS[S][1]:
        if rng.random() < .5: fs.append((rng.choice('ab') + l, rng.choice([('dot', ('x', 0), l), ('lam', ('app', ('dot', ('x', 1), l), ('x', 0))), ('app', ('lam', ('x', 0)), ('dot', ('x', 0), l))])))
    if rng.random() < .3: fs.append(('o', ('app', ('lam', ('x', 0)), ('lam', ('x', 0)))))
    return ('rec', tuple(sorted(dict(fs).items())))
def focus(rng):
    S = rng.choice(list(SIGS)); ts, fs, rest = SIGS[S]; arg = {}
    for l, ar in ts: arg[l] = ('tc', rng.randrange(3))
    for l in fs: arg[l] = {'mk': ('lam', rng.choice([I, ('x', 0), ('rec', (('v', ('x', 0)),))])), 'un': ('lam', rng.choice([('x', 0), ('dot', ('x', 0), 'v')])), 'id': ('lam', ('x', 0)), 'a': I}[l]
    if rest is not None:
        for l in rng.sample(['id', 'a', 'b', 'c', 't', 'h'], rng.randint(0, 3)):
            if l not in arg: arg[l] = ('tc', rng.randrange(3)) if l == 't' else rng.choice([I, B, ('lam', ('x', 0)), ('lam', ('x', 0)), ('lam', ('lam', ('x', 1))), ('app', ('lam', ('x', 0)), ('lam', ('x', 0))), ('rec', (('id', ('lam', ('x', 0))),))])
    a = ('rec', tuple(sorted(arg.items())))
    call = ('appF', 0, a) if rng.random() < .6 else ('let', a, ('appF', 1, ('x', 0)))
    use = rng.random()
    if use < .25: call = ('let', call, gen(rng, 2, ['v', 'F']))
    elif use < .4: call = ('dot', call, rng.choice(['f', 'g']))
    return ('letF', S, fun_body(rng, S), call)

if __name__ == '__main__':
    ap = argparse.ArgumentParser(); ap.add_argument('--rule', default='poly', choices=['poly', 'free', 'loose']); ap.add_argument('--time', type=float, default=60)
    ap.add_argument('--seed', type=int, default=0); ap.add_argument('--depth', type=int, default=4); ap.add_argument('--show', type=int, default=6); ap.add_argument('--focus', type=float, default=.5)
    ap.add_argument('--con', action='store_true', help='unannotated functions take modules with type constructors')
    A = ap.parse_args()
    if A.con: CON = True; UNIV += [rec({'a': I, 't': TCS[0]}), rec({'t': TCS[1]}), rec({'id': arr(I, I), 't': TCS[2]}), arr(rec({'t': TCS[1]}), I)]
    rng = random.Random(A.seed); t0 = time.time(); made = typable = many = big = 0; found = {}; shown = 0; calls = 0; contra = 0
    while time.time() - t0 < A.time:
        e = focus(rng) if rng.random() < A.focus else gen(rng, A.depth, []); made += 1
        try: n, bad = check(e, A.rule, rng)
        except (TooBig, RecursionError): big += 1; continue
        if n: typable += 1; many += n > 1; calls += 'appF' in repr(e)
        if bad:
            s = pp(e)
            if s not in found: found[s] = bad; contra += 'rfun' in repr(e)
    for s, (tl, t) in sorted(found.items(), key=lambda p: len(p[0]))[:A.show]:
        print('NO BEST TYPE:', s); print('   types:', '   '.join(show(u) for u in tl[:3]), f"  ({len(tl)})"); print('  ', t)
    print(f"rule {A.rule}: {made} programs, {big} skipped, {typable} typable ({calls} with a functor call), {many} with several types, {len(found)} without a best type" + (f" ({contra} use a rest as a parameter type)" if found else ''))
