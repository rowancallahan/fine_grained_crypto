"""Masked sorter of n keys of 2 bits: an SL family containing all sorter outputs whose loss under
(top bits := 0) is hoped to be exactly 2n.  Variables: y_i = low bit of key i (low vars),
x_i = top bit of key i (high vars)."""
import random, sys, json
from mask import Fam, xor_chain, and_terms

PLIT = 0.9
class M:
    def __init__(self, W, lits, c, true): self.W, self.lits, self.c, self.true = W, tuple(lits), c, true

def chk(F, m):
    t = m.W
    for l in m.lits: t ^= l
    if m.c: t ^= F.full
    assert t == m.true

def pool_pick(F, rng, k):
    out = []
    while len(out) < k:
        if rng.random() < PLIT:
            t = F.y(rng.randrange(F.ny))
        else:
            a, b = rng.sample(range(F.ny), 2)
            t = F.add((rng.randrange(2), rng.randrange(2)), F.y(a), F.y(b))
            if t is None: continue
        if t not in out: out.append(t)
    return out

def _mand(F, v, w, fresh, rng):
    terms = []; const = 0
    def prod(P, Q):
        nonlocal const
        if P == Q: terms.append(P); return True
        if P == 0 or Q == 0: return True
        r = and_terms(F, P, Q, rng)
        if r is None: return False
        terms.extend(r[0]); const ^= r[1]; return True
    if not prod(v.W, w.W): return None
    for b in w.lits:
        if not prod(v.W, b): return None
    if w.c: terms.append(v.W)
    for a in v.lits:
        if not prod(a, w.W): return None
    if v.c: terms.append(w.W)
    for a in v.lits:
        for b in w.lits:
            if not prod(a, b): return None
    if w.c: terms.extend(v.lits)
    if v.c: terms.extend(w.lits)
    const ^= (v.c & w.c)
    terms.extend(fresh)
    r = xor_chain(F, terms, rng)
    if r is None: return None
    R, c2 = r
    return M(R, fresh, const ^ c2, v.true & w.true)

def remask(F, m, rng):
    p = pool_pick(F, rng, 1)[0]
    if m.W in F.var or m.W in (0, F.full): return m
    r = F.add('xor', m.W, p)
    if r is None: return None
    lits = [l for l in m.lits if l != p] if p in m.lits else list(m.lits) + [p]
    return M(r, lits, m.c, m.true)

def mand(F, v0, w0, rng, reps=200):
    for rep in range(reps):
        snap = F.snapshot()
        v, w = v0, w0
        if rep >= 3:
            if rng.random() < 0.7: v = remask(F, v, rng)
            if v is not None and rng.random() < 0.7: w = remask(F, w, rng)
            if v is None or w is None: F.restore(snap); continue
        fresh = pool_pick(F, rng, rng.choice((2, 2, 3)))
        m = _mand(F, v, w, fresh, rng)
        if m is not None and m.W not in F.var and m.W not in (0, F.full):
            chk(F, m); return m
        F.restore(snap)
    raise RuntimeError("mand failed")

def neg(F, m): return M(m.W, m.lits, m.c ^ 1, m.true ^ F.full)
def mor(F, v, w, rng): return neg(F, mand(F, neg(F, v), neg(F, w), rng))

def mxor(F, v, w, rng, reps=60):
    for rep in range(reps):
        snap = F.snapshot()
        extra = [] if rep == 0 else pool_pick(F, rng, 1)
        r = xor_chain(F, [v.W, w.W] + extra, rng)
        if r is not None:
            R, c2 = r
            cnt = {}
            for l in list(v.lits) + list(w.lits) + extra: cnt[l] = cnt.get(l, 0) ^ 1
            m = M(R, [l for l, c in cnt.items() if c], v.c ^ w.c ^ c2, v.true ^ w.true)
            chk(F, m); return m
        F.restore(snap)
    raise RuntimeError("mxor failed")

def reveal(F, m, rng, lost_ok=False):
    """exact wire for m.true by an xor chain (only the last gate may be lost if lost_ok)"""
    for rep in range(30):
        snap = F.snapshot()
        r = xor_chain(F, [m.W] + list(m.lits), rng, final_lost=lost_ok)
        if r is not None:
            R, c2 = r
            if m.c ^ c2:
                R = F.add((1, 1), R, 0, allow_lost=lost_ok)
            assert R == m.true
            return R
        F.restore(snap)
    raise RuntimeError("reveal failed")

def unmask_top(F, m, rng, reps=3000):
    """m masks T with T(x=0)=0: U = T or (s&s2), V = T or (~s&s2), T = U & V (one lost gate)."""
    T = m.true
    for rep in range(reps):
        snap = F.snapshot()
        q1 = pool_pick(F, rng, 1)[0]
        pure = [t for t in F.order if all(((t >> (k * F.ysize)) & F.yfull) == (t & F.yfull) for k in (1, 2, 5, F.size // F.ysize - 1))]
        q2 = rng.choice(pure)
        bad = False
        for pol in (0, 1):
            pi = (q1 ^ (F.full if pol else 0)) & q2
            if F.status(pi) != 'surv': bad = True
        if bad or F.ynorm((q1 & q2) & F.yfull) == F.ynorm(((q1 ^ F.full) & q2) & F.yfull):
            F.restore(snap); continue
        ok = True; outs = []
        for pol in (0, 1):
            terms = [m.W] + list(m.lits); const = m.c
            cc = m.c ^ 1; first = True
            for X in [m.W] + list(m.lits):
                if X is m.W or X == m.W: jj = 0
                elif first and cc: jj = 1; first = False
                else: jj = 0; first = False
                if rng.random() < 0.5:
                    g = F.add((pol, jj), q1, X)
                    if g is None: ok = False; break
                    g2 = F.add((0, 0), g, q2)
                else:
                    g = F.add((0, jj), q2, X)
                    if g is None: ok = False; break
                    g2 = F.add((0, pol), g, q1)
                if g2 is None: ok = False; break
                terms.append(g2)
            if not ok: break
            if cc and first: ok = False; break
            r = xor_chain(F, terms, rng)
            if r is None: ok = False; break
            U, c2 = r; const ^= c2
            want = T | ((q1 ^ (F.full if pol else 0)) & q2)
            if (U ^ (F.full if const else 0)) != want: ok = False; break
            outs.append((U, const))
        if ok:
            (U, cu), (Vv, cv) = outs
            Tt = F.add((cu, cv), U, Vv, allow_lost=True)
            assert Tt == T
            return Tt
        F.restore(snap)
    raise RuntimeError("unmask failed")

NETS = {2: [(0, 1)], 3: [(0, 1), (1, 2), (0, 1)], 4: [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]}

def build(n, w, seed):
    rng = random.Random(seed)
    ny = n * (w - 1)
    F = Fam(n, ny)
    K = []
    for i in range(n):
        l, l2 = rng.sample(range(ny), 2)
        G = F.add('xor', F.x(i), F.y(l), allow_lost=True)
        r = F.add('xor', G, F.y(l2))
        assert r is not None
        bits = [M(r, [F.y(l), F.y(l2)], 0, F.x(i))]
        for j in range(w - 1):
            t = F.y(i * (w - 1) + j)
            bits.append(M(t, [], 0, t))
        K.append(bits)
    for (a, b) in NETS[n]:
        A, B = K[a], K[b]
        g = None; ts = [None] * w
        for j in range(w - 1, -1, -1):
            ts[j] = mxor(F, A[j], B[j], rng)
            h = mand(F, A[j], neg(F, B[j]), rng)
            g = h if g is None else mxor(F, h, mand(F, neg(F, ts[j]), g, rng), rng)
        mn = []; mx = []
        for j in range(w):
            p = mand(F, g, ts[j], rng)
            mx.append(mxor(F, B[j], p, rng)); mn.append(mxor(F, A[j], p, rng))
        K[a], K[b] = mn, mx
    outs = []
    for i in range(n):
        outs.append(unmask_top(F, K[i][0], rng))
        for j in range(1, w):
            outs.append(reveal(F, K[i][j], rng))
    return F, outs

def sorter_tables(F, n, w):
    """true outputs: key i = (x_i, y_{i,1..w-1}) big-endian, ascending; list key by key, top bit first"""
    tabs = [0] * (n * w)
    ny = n * (w - 1)
    for a in range(F.size):
        keys = []
        for i in range(n):
            bits = [(a >> (ny + i)) & 1] + [(a >> (i * (w - 1) + j)) & 1 for j in range(w - 1)]
            keys.append(tuple(bits))
        keys.sort()
        for i, k in enumerate(keys):
            for j in range(w):
                if k[j]: tabs[i * w + j] |= 1 << a
    return tabs

if __name__ == '__main__':
    n = int(sys.argv[1]); w = int(sys.argv[2]); seed = int(sys.argv[3])
    F, outs = build(n, w, seed)
    want = sorter_tables(F, n, w)
    assert outs == want, "not a sorter"
    S = F.order
    cls = set(F.norm(t) for t in S) - F.triv
    r = set(F.ynorm(t & F.yfull) for t in S) - F.ytriv
    print("n=%d w=%d seed=%d |S|=%d N(S)=%d N(S|top=0)=%d loss=%d (2n=%d, 3n-3=%d)" %
          (n, w, seed, len(S), len(cls), len(r), len(cls) - len(r), 2 * n, 3 * n - 3))
    idx = {0: 0}
    for i, t in enumerate(F.var): idx[t] = i + 1
    g = []
    for t in F.order:
        op, a, b = F.defs[t]
        g.append(['xor' if op == 'xor' else 'and%d%d' % op, idx[a], idx[b]]); idx[t] = len(idx)
    json.dump({'nx': n, 'ny': F.ny, 'w': w, 'gates': g, 'outputs': [idx[t] for t in outs]},
              open('sorter_%d_%d_%d.json' % (n, w, seed), 'w'))
