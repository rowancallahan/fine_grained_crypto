"""M3SEARCH library: circuits as DAGs over bigint truth tables (2^V bits, input z: variable v = bit v of z, key i bit j = var i*w+j, j=0 top).
Wire ids: -1 const0, 0..V-1 variables, >=V gate ids.  Circuit = dict(n,w,order=[ids], g={id:(op4,a,b)}, outputs=[ids]).
N, kills follow Lean defs (classes up to complement; trivial = const or +-literal; S = tables of LIVE gates).
Cross-checked against h3check_impl2.py (see m3_verify.py)."""
import json, itertools, random

class Ctx:
    def __init__(s, n, w):
        s.n, s.w = n, w; s.V = V = n * w; s.R = 1 << V; s.full = (1 << s.R) - 1
        s.X = []
        for v in range(V):
            t = 0
            for z in range(s.R):
                if (z >> v) & 1: t |= 1 << z
            s.X.append(t)
        s.M0 = [s.full ^ s.X[v] for v in range(V)]       # positions with bit v = 0
        s.triv = {0, s.full}
        for x in s.X: s.triv |= {x, s.full ^ x}
        s.tops = [i * w for i in range(n)]
    def norm(s, f): return s.full ^ f if f & 1 else f
    def restrict(s, f, v, c):
        sh = 1 << v
        if c == 0: h = f & s.M0[v]
        else: h = (f >> sh) & s.M0[v]
        return h | (h << sh)
    def apply(s, op, u, v):
        # op indexed [2a+b]
        r = 0
        if op[0]: r |= (s.full ^ u) & (s.full ^ v)
        if op[1]: r |= (s.full ^ u) & v
        if op[2]: r |= u & (s.full ^ v)
        if op[3]: r |= u & v
        return r

def load(path, ctx=None):
    c = json.load(open(path)); n, w = c['n'], c['w']; V = n * w
    ctx = ctx or Ctx(n, w)
    order = []; g = {}
    for k, (op, a, b) in enumerate(c['gates']):
        gid = V + k; g[gid] = (tuple(op), a, b); order.append(gid)
    C = dict(n=n, w=w, order=order, g=g, outputs=list(c['outputs']), nextid=V + len(order))
    return prune(C), ctx

def live(C):
    V = C['n'] * C['w']; need = set(o for o in C['outputs'] if o >= V); st = list(need)
    while st:
        x = st.pop(); _, a, b = C['g'][x]
        for y in (a, b):
            if y >= V and y not in need: need.add(y); st.append(y)
    return need

def prune(C):
    L = live(C); C = dict(C); C['order'] = [x for x in C['order'] if x in L]; C['g'] = {x: C['g'][x] for x in C['order']}; return C

def tables(C, ctx):
    T = {-1: 0}
    for v in range(ctx.V): T[v] = ctx.X[v]
    for x in C['order']:
        op, a, b = C['g'][x]; T[x] = ctx.apply(op, T[a], T[b])
    return T

def members(C, ctx, T=None):
    T = T or tables(C, ctx); return {T[x] for x in C['order']}

def Ncls(ctx, S): return len({ctx.norm(f) for f in S if f not in ctx.triv})

def image(ctx, S, v, c): return {ctx.restrict(f, v, c) for f in S}

def kills(ctx, S):
    N0 = Ncls(ctx, S); return N0, {(i, c): N0 - Ncls(ctx, image(ctx, S, t, c)) for i, t in enumerate(ctx.tops) for c in (0, 1)}

def is_sort(C, ctx, T=None):
    T = T or tables(C, ctx); n, w, V = C['n'], C['w'], ctx.V
    out = [T[o] for o in C['outputs']]
    for z in range(ctx.R):
        ink = [sum(((z >> (i * w + j)) & 1) << (w - 1 - j) for j in range(w)) for i in range(n)]
        ob = [(t >> z) & 1 for t in out]
        outk = [sum(ob[i * w + j] << (w - 1 - j) for j in range(w)) for i in range(n)]
        if outk != sorted(ink): return False
    return True

def sl_ok(C, ctx):
    T = tables(C, ctx); atoms = {0, ctx.full} | set(ctx.X); seen = set(); pos = {}
    for x in C['order']:
        op, a, b = C['g'][x]
        for y in (a, b):
            if y >= ctx.V and y not in pos: return False
            if T[y] not in atoms and T[y] not in seen: return False
        pos[x] = 1; seen.add(T[x])
    return True

def to_json(C, ctx, path):
    V = ctx.V; idm = {x: V + k for k, x in enumerate(C['order'])}
    f = lambda y: y if y < V else idm[y]
    json.dump(dict(n=C['n'], w=C['w'], gates=[[list(C['g'][x][0]), f(C['g'][x][1]), f(C['g'][x][2])] for x in C['order']],
                   outputs=[f(o) for o in C['outputs']]), open(path, 'w'))

def copy(C): return dict(C, order=list(C['order']), g=dict(C['g']), outputs=list(C['outputs']))

def add_xor_pad(C, ctx, a, p, T):
    """Insert g = a xor p and h = g xor p (table of a) just before the first user of a (or output use) and rewire that user to h.
    Needs wire p to be before that user.  S gains class(a xor p).  Returns new circuit or None."""
    V = ctx.V; order = C['order']; pos = {x: k for k, x in enumerate(order)}
    users = [x for x in order if a in C['g'][x][1:]]
    if not users: return None
    o = users[0]; k = pos[o]
    if p >= V and (p not in pos or pos[p] >= k): return None
    XOR = (0, 1, 1, 0); gid = C['nextid']; hid = gid + 1
    D = copy(C); D['nextid'] = gid + 2
    D['g'][gid] = (XOR, a, p); D['g'][hid] = (XOR, gid, p)
    D['order'] = order[:k] + [gid, hid] + order[k:]
    op, x, y = D['g'][o]
    D['g'][o] = (op, hid if x == a else x, hid if y == a else y)
    return D
