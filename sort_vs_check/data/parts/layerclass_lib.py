"""Layer-peel class typing for two-key (n=2) sorter families.
Circuit: w, gates=[(a,b,op4)] (wire t -> 2w+t), variables: a_i = i, b_i = w+i (bit 0 = MSB). Tables over the full 2^(2w) cube,
row index bit (V-1-v) = variable v.  Classes are up to complement (norm)."""
import numpy as np, functools

def norm(t): return (t ^ 1).tobytes() if t[0] else t.tobytes()

class Ctx:
    def __init__(s, w):
        s.w = w; s.V = V = 2 * w; s.R = 1 << V; s.r = np.arange(s.R, dtype=np.int64)
        s.var = [((s.r >> (V - 1 - v)) & 1).astype(np.uint8) for v in range(V)]
        s.pm = lambda p: (1 << (V - 1 - p)) | (1 << (V - 1 - (w + p)))   # both bits of position p
        # swap a<->b
        sig = np.zeros(s.R, dtype=np.int64)
        for v in range(V):
            u = (v + w) % V
            sig |= ((s.r >> (V - 1 - v)) & 1) << (V - 1 - u)
        s.sig = sig
        # equal-bit flip maps
        s.eiidx = []
        for p in range(w):
            eq = s.var[p] == s.var[w + p]
            s.eiidx.append(np.where(eq, s.r ^ s.pm(p), s.r))
        # comparison state of positions j..v (0 eq, 1 gt (a>b), 2 lt)
        s.st = {}
        for j in range(w):
            for v in range(j, w):
                st = np.zeros(s.R, dtype=np.int8); done = np.zeros(s.R, bool)
                for p in range(j, v + 1):
                    a = s.var[p]; b = s.var[w + p]
                    g = (~done) & (a > b); l = (~done) & (a < b)
                    st[g] = 1; st[l] = 2; done |= g | l
                s.st[(j, v)] = st
    def zidx(s, layers, c):
        m = 0
        for p in layers: m |= s.pm(p)
        return (s.r & ~m) | (m if c else 0)
    def depends(s, f, v):
        sh = s.V - 1 - v
        return bool(np.any(f != f[s.r ^ (1 << sh)]))
    def support(s, f):
        return [p for p in range(s.w) if s.depends(f, p) or s.depends(f, s.w + p)]
    def sym(s, f):
        g = f[s.sig]; return bool(np.array_equal(g, f) or np.array_equal(g, f ^ 1))
    def ei(s, f):
        return all(np.array_equal(f[ix], f) for ix in s.eiidx)
    def factors(s, f, key):
        st = s.st[key]
        for k in (0, 1, 2):
            x = f[st == k]
            if x.size and (x.min() != x.max()): return False
        return True

def evaluate(ctx, gates):
    cols = list(ctx.var)
    for a, b, op in gates:
        A = cols[a]; B = cols[b]; t = np.zeros_like(A)
        for k, (p, q) in enumerate(((0, 0), (0, 1), (1, 0), (1, 1))):
            if op[k]: t |= ((A == p) & (B == q)).astype(np.uint8)
        cols.append(t)
    return cols

def targets(ctx):
    w = ctx.w; a = np.zeros(ctx.R, dtype=np.int64); b = np.zeros(ctx.R, dtype=np.int64)
    for p in range(w):
        a = 2 * a + ctx.var[p]; b = 2 * b + ctx.var[w + p]
    mn = np.minimum(a, b); mx = np.maximum(a, b); T = []
    for j in range(w): T.append(((mn >> (w - 1 - j)) & 1).astype(np.uint8))
    for j in range(w): T.append(((mx >> (w - 1 - j)) & 1).astype(np.uint8))
    return T

def find_outputs(ctx, cols):
    """output wire per target class (up to complement); None if missing"""
    T = targets(ctx); idx = {}
    for i, t in enumerate(cols):
        idx.setdefault(norm(t), i)
    outs = [idx.get(norm(t)) for t in T]
    return outs

def classify(ctx, f, j, top_out_norms, low_out_norms):
    """type of class function f (table in the cube of F_j), top layer j.  Returns (type, subtype)."""
    P = ctx.support(f)
    if j not in P: return ('O', 'nodep')
    nf = norm(f)
    if nf in top_out_norms: return ('T', 'out')
    if P == [j]:
        if ctx.sym(f): return ('D', 'D1')
        return ('C', 'C1')
    for v in range(j, ctx.w):
        if ctx.factors(f, (j, v)):
            if ctx.sym(f): return ('D', 'Dm')
            return ('C', 'Cm')
    if nf in low_out_norms: return ('M', 'Mout')
    return ('M', 'Mx' if not ctx.ei(f) else 'Men')

def cones(gates, V):
    """cone[i] = set of gate indices (0-based) feeding wire V+i incl. itself"""
    cone = []
    for i, (a, b, op) in enumerate(gates):
        s = {i}
        for x in (a, b):
            if x >= V: s |= cone[x - V]
        cone.append(s)
    return cone

def peel_family(w, gates, c=0, ctx=None, ctxcache={}):
    """peel layers 0..w-2 (Z(j,c) sequentially).  Returns list per layer of dict with N, Nnext, dead=[(gate_idx, type, subtype, kind)] and flag info"""
    ctx = ctx or ctxcache.setdefault(w, Ctx(w)); V = ctx.V
    cols = evaluate(ctx, gates); outs = find_outputs(ctx, cols)
    assert all(o is not None for o in outs)
    cn = cones(gates, V)
    res = []
    for j in range(w - 1):
        zi = ctx.zidx(range(j), c); Fj = [cols[V + i][zi] for i in range(len(gates))]
        free_lits = [ctx.var[v][zi] for v in range(V)]
        triv = {norm(np.zeros(ctx.R, dtype=np.uint8))} | {norm(l) for l in free_lits}
        zj = ctx.zidx(range(j + 1), c)
        triv_next = {norm(np.zeros(ctx.R, dtype=np.uint8))} | {norm(ctx.var[v][zj]) for v in range(V)}
        top = {norm(cols[outs[j]][zi]), norm(cols[outs[j + w]][zi])}
        low = {norm(cols[outs[p]][zi]) for p in range(j + 1, w)} | {norm(cols[outs[p + w]][zi]) for p in range(j + 1, w)}
        # flag classes gt/lt over positions j..w-1
        st = ctx.st[(j, w - 1)]
        flags = {norm((st == 1).astype(np.uint8)), norm((st == 2).astype(np.uint8))}
        flaggate = [i for i, t in enumerate(Fj) if norm(t) in flags]
        flagcone = set()
        if flaggate:
            best = min(flaggate, key=lambda i: len(cn[i])); flagcone = cn[best]
        members = {}  # norm -> list of gate idx
        order = []
        for i, t in enumerate(Fj):
            n = norm(t)
            if n in triv: continue
            if n not in members: members[n] = []; order.append(n)
            members[n].append(i)
        N = len(order)
        groups = {}; info = {}
        for n in order:
            i = members[n][0]; t = Fj[i]; im = t[zj]; nim = norm(im)
            info[n] = (nim, bool(np.array_equal(im, t) or np.array_equal(im, t ^ 1)))
            groups.setdefault(nim, []).append(n)
        dead = []
        zero = norm(np.zeros(ctx.R, dtype=np.uint8))
        for nim, g in groups.items():
            if nim == zero or nim in triv_next:
                kind = 'const' if nim == zero else 'lit'; dd = g
            else:
                surv = [n for n in g if info[n][1]]
                s0 = surv[0] if surv else g[0]
                dd = [n for n in g if n != s0]; kind = 'merge'
            for n in dd:
                i = members[n][0]; f = Fj[i]
                ty, sub = classify(ctx, f, j, top, low)
                sflag = None
                if flaggate:
                    infl = any(k in flagcone for k in members[n])
                    sty = ty
                    if ty not in ('T', 'D', 'O'): sty = 'C' if infl else 'M'
                    sflag = sty
                dead.append({'gate': i, 'type': ty, 'sub': sub, 'kind': kind, 'S': sflag, 'supp': ctx.support(f)})
        nxt = len(set(norm(f[zj]) for f in Fj) - triv_next - set())
        # N_{j+1} computed independently from F_{j+1}
        zi2 = zj; Fn = [cols[V + i][zi2] for i in range(len(gates))]
        Nn = len({norm(t) for t in Fn} - triv_next)
        assert N - Nn == len(dead), (N, Nn, len(dead))
        res.append({'j': j, 'N': N, 'Nnext': Nn, 'dead': dead, 'hasflag': bool(flaggate)})
    return res
