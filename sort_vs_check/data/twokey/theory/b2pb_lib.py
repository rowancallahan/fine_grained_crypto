"""b2pb: per-bit semantic kill'_j = M(S_{j-1}) - M(S_j), S_j = image of circuit under fixing the first j bits (in `order`) of key k to c.
M = min SL subfamily (classes up to complement, nontrivial = non-const/non-free-literal) containing the images of ALL circuit outputs.
Reuses b2kk_lib (sem truth tables / struct hashing)."""
import sys, os, time, json
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from b2kk_lib import *
import b2kk_lib as K

class P:
    def __init__(s, C, fixed, mode='sem'):
        s.C = C; n, w = C['n'], C['w']; N = n * w; s.N = N
        f = classes_sem if mode == 'sem' else classes_struct
        cls, nc = f(C, fixed); s.cls = cls; s.ncls = nc; s.fixed = fixed
        s.opts = {y: set() for y in range(nc)}
        for gi in live(C):
            a, b, tt = C['gates'][gi]; y = cls[N + gi]
            if y is None: continue
            ins = frozenset(x for x in (cls.get(a), cls.get(b)) if x is not None)
            if y in ins: continue
            s.opts[y].add(ins)
        s.outs = sorted({cls[o] for o in C['outputs'] if cls.get(o) is not None})
        s.reach = K.Img._reach(s)
    lfp = K.Img.lfp; valid = K.Img.valid; cone = K.Img.cone; trim = K.Img.trim; exact = K.Img.exact

def measure(P_, tmax=25):
    cn, _ = P_.cone(6)
    ex = P_.exact(tmax) if tmax else None
    return (ex if ex is not None else cn), ex is not None, cn

def categories(C, Pp, Pn, bitpos):
    """syntactic death categories of the step Pp -> Pn (fixing wire bitpos)."""
    N = Pp.N; cp, cn = Pp.cls, Pn.cls; LV = live(C); outw = set(C['outputs'])
    wire2gate = {N + gi: gi for gi in LV}
    T = {y for y in range(Pp.ncls)}; fib = {}
    for gi in LV:
        y = cp[N + gi]
        if y is None: continue
        fib.setdefault(y, set()).add(cn[N + gi])
    T = {y for y, v in fib.items() if v == {None}}
    img = {}
    for y, v in fib.items():
        if v != {None}: img.setdefault(next(iter(v - {None})), set()).add(y)
    merges = sum(len(v) - 1 for v in img.values())
    O = set(); Gin = set(); Rd = set()
    for gi in LV:
        a, b, tt = C['gates'][gi]; y = cp[N + gi]
        if y is None: continue
        if a == bitpos or b == bitpos: Rd.add(y)
        if N + gi in outw and y in T:
            O.add(y)
            for x in (a, b):
                if cp.get(x) is not None and cp[x] in T: Gin.add(cp[x])
    return dict(T=len(T), O=len(O), Gin=len(Gin - O), Rd=len(Rd), RdT=len(Rd & T), RdM=len(Rd - T), merges=merges, syn=Pp.ncls - Pn.ncls)

def perbit(C, k, c, order, mode='sem', tmax=25):
    w = C['w']; fixed = {}; res = []
    Pp = P(C, fixed, mode); Mp, exp, cnp = measure(Pp, tmax)
    rows = [dict(j=0, M=Mp, exact=exp, N=Pp.ncls)]
    for j, b in enumerate(order, 1):
        pos = k * w + b; fixed = dict(fixed); fixed[pos] = c
        Pn = P(C, fixed, mode); Mn, exn, cnn = measure(Pn, tmax)
        cat = categories(C, Pp, Pn, pos)
        rows.append(dict(j=j, bit=b, M=Mn, exact=exn and exp, N=Pn.ncls, kp=Mp - Mn, **cat))
        Pp, Mp, exp = Pn, Mn, exn
    return rows
