"""iso.py -- exact tools for the isolated-mask question (Cell33ThinMask.lean: IsolatedMaskImpossible).
Truth tables are Python ints on the cube {0,1}^n; variable v is bit (n-1-v) of the point index (as kf.py / thinmask.py).
Everything below implements the Lean definitions verbatim (Triv, norm, N, Sym2, KSet, Masked, TwoKill, lemma_K hypotheses)."""
import itertools

class Cube:
    def __init__(s, n):
        s.n = n; s.P = 1 << n; s.full = (1 << s.P) - 1
        s.X = []
        for v in range(n):
            m = 0
            for k in range(s.P):
                if (k >> (n - 1 - v)) & 1: m |= 1 << k
            s.X.append(m)
        s.triv = {0, s.full}
        for v in range(n): s.triv.add(s.X[v]); s.triv.add(s.full ^ s.X[v])
        s._sub = {}
    def sub_map(s, v, c):
        key = (v, c)
        if key not in s._sub:
            b = 1 << (s.n - 1 - v)
            s._sub[key] = [(k | b) if c else (k & ~b) for k in range(s.P)]
        return s._sub[key]
    def restrict(s, f, v, c):
        mp = s.sub_map(v, c); r = 0
        for k in range(s.P):
            if (f >> mp[k]) & 1: r |= 1 << k
        return r
    def restrict_all(s, f, rho):
        for v, c in rho: f = s.restrict(f, v, c)
        return f
    def nm(s, f): return s.full ^ f if f & 1 else f
    def isTriv(s, f): return f in s.triv
    def dep(s, f, v): return s.restrict(f, v, 0) != s.restrict(f, v, 1)
    def gate(s, op, a, b):
        """op = (f00,f01,f10,f11)"""
        r = 0
        for k, (p, q) in enumerate(((0, 0), (0, 1), (1, 0), (1, 1))):
            if op[k]:
                r |= ((a if p else s.full ^ a) & (b if q else s.full ^ b))
        return r
    def sym2(s, f, x, y):
        bx, by = s.n - 1 - x, s.n - 1 - y; r = 0
        for k in range(s.P):
            d = ((k >> bx) ^ (k >> by)) & 1
            kk = k ^ (d << bx) ^ (d << by)
            if (f >> kk) & 1: r |= 1 << k
        return r == f

def image(C, S, rho):
    return {C.restrict_all(f, rho) for f in S}

def Ncls(C, S): return len({C.nm(f) for f in S if not C.isTriv(f)})

def twoVarClasses(C, S, x, y):
    out = set()
    for f in S:
        if C.isTriv(f): continue
        if all(not C.dep(f, v) for v in range(C.n) if v not in (x, y)): out.add(C.nm(f))
    return out

def kset(C, S, x, y, g): return {C.nm(g)} | twoVarClasses(C, S, x, y)

def collapse_hyp(C, S, x, y, g, t):
    sym = [h for h in S if not C.isTriv(h) and C.sym2(h, x, y)]
    for c in (0, 1):
        gc = C.restrict(g, t, c)
        if C.isTriv(gc): continue
        if not any(C.nm(C.restrict(h, t, c)) == C.nm(gc) for h in sym): return False
    return True

def indep(C, f, t): return not C.dep(f, t)

def masked(C, tp, c, S):
    """Lean Mask.Masked tp c S.  S: set of tt (members).  returns list of (g, type)"""
    S = set(S); W = set(S) | {0, C.full} | set(C.X)
    nont = [f for f in S if not C.isTriv(f)]
    dep_f = {f: C.dep(f, tp) for f in nont}
    res = []
    indepW = [h for h in W if not C.dep(h, tp)]
    for g in nont:
        if not dep_f[g]: continue
        # g = op(z t, h z) with h indep wire
        ok = False
        g0, g1 = C.restrict(g, tp, 0), C.restrict(g, tp, 1)
        for h in indepW:
            if funcof(C, g0, h) and funcof(C, g1, h): ok = True; break
        if not ok: continue
        # Thru: every nontrivial f changing with t only where g changes
        gch = g0 ^ g1
        if any((C.restrict(f, tp, 0) ^ C.restrict(f, tp, 1)) & ~gch & C.full for f in nont): continue
        c1 = all(C.nm(f) == C.nm(g) for f in nont if dep_f[f])
        gc = C.restrict(g, tp, c)
        c2 = gc not in (0, C.full)
        if c1 or c2: res.append((g, 'and' if (g0 in (0, C.full) or g1 in (0, C.full)) else 'xor', c1, c2))
    return res

def funcof(C, f, h):
    """f is a function of h pointwise (f constant on h=0 and on h=1)"""
    for hv in (h, C.full ^ h):
        v = f & hv
        if v != 0 and v != hv: return False
    return True

def twokill(C, t, c, S):
    """Lean Mask.TwoKill t c S, brute force over classes. returns witness or None"""
    S = [f for f in set(S)]
    cls = {}
    for f in S:
        if not C.isTriv(f): cls.setdefault(C.nm(f), f)
    img = {k: C.restrict(f, t, c) for k, f in cls.items()}
    keys = list(cls)
    def good(a, k1, k2):
        im = img[a]
        if C.isTriv(im): return True
        nm = C.nm(im)
        return any(k not in (k1, k2) and C.nm(img[k]) == nm for k in keys)
    for k1, k2 in itertools.combinations(keys, 2):
        if good(k1, k1, k2) and good(k2, k1, k2): return (cls[k1], cls[k2])
    return None
