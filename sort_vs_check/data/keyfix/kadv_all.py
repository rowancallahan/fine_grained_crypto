"""Masked sorter resisting ALL extreme key fixings simultaneously: key k := 0^w and key k := 1^w, every k.
Variables v = i*w + j (key i, bit j, j = 0 MSB); table bit a = value on the input whose var v is bit v of a.
Bottom layer: prefix-XOR chain P_1 = v1 xor v2, P_i = P_{i-1} xor v_{i+1} over all variables; each true bit
is then carried masked by P-wires, and the sort network is evaluated by masked arithmetic (data/blockzero)."""
import sys, os, random, json
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'blockzero'))
import sorter as S
from sorter import M, mand, mxor, reveal, neg, NETS
import kf

class MF:
    def __init__(self, n, w, restr):
        self.n, self.w = n, w; self.V = V = n * w; self.size = 1 << V; self.full = (1 << self.size) - 1
        A = np.arange(self.size)
        self.var = [int(''.join('1' if (a >> v) & 1 else '0' for a in reversed(range(self.size))), 2) for v in range(V)]
        self.sels = []
        for (k, c) in restr:
            sel = np.ones(self.size, bool)
            for j in range(w): sel &= ((A >> (k * w + j)) & 1) == ((c >> (w - 1 - j)) & 1)
            self.sels.append((np.nonzero(sel)[0], [v for v in range(V) if v // w != k]))
        self.triv = {0} | {self.norm(t) for t in self.var}
        self.rtriv = []
        for idx, free in self.sels:
            s = {self.rnorm(0, idx)} | {self.rnorm(self.var[v], idx) for v in free}
            self.rtriv.append(s)
        self.cls = set(); self.rcls = [set() for _ in self.sels]
        self.defs = {}; self.order = []; self.pool = []; self.grow = False
    def bits(self, t): return np.frombuffer(t.to_bytes(self.size // 8, 'little'), np.uint8)
    def rnorm(self, t, idx):
        b = np.unpackbits(self.bits(t), bitorder='little')[idx]
        if b[0]: b = b ^ 1
        return np.packbits(b).tobytes()
    def norm(self, t): return (t ^ self.full) if (t & 1) else t
    def y(self, i): return self.var[i]
    def wire_ok(self, t): return t in (0, self.full) or t in self.var or t in self.defs
    def rkeys(self, t): return [self.rnorm(t, idx) for idx, _ in self.sels]
    def status(self, t):
        if self.norm(t) in self.triv or self.norm(t) in self.cls: return 'old'
        for r, key in enumerate(self.rkeys(t)):
            if key in self.rtriv[r] or key in self.rcls[r]: return 'lost'
        return 'surv'
    def add(self, op, a, b, allow_lost=False):
        assert self.wire_ok(a) and self.wire_ok(b)
        if op == 'xor': t = a ^ b
        else:
            i, j = op; t = (a ^ (self.full if i else 0)) & (b ^ (self.full if j else 0))
        st = self.status(t)
        if st == 'lost' and not allow_lost: return None
        if t not in self.defs and t not in self.var and t not in (0, self.full):
            self.defs[t] = (op, a, b); self.order.append(t)
        if st == 'surv' and self.grow: self.pool.append(t)
        if st != 'old':
            self.cls.add(self.norm(t))
            for r, key in enumerate(self.rkeys(t)):
                if key not in self.rtriv[r]: self.rcls[r].add(key)
        return t
    def snapshot(self): return (set(self.cls), [set(s) for s in self.rcls], dict(self.defs), list(self.order), list(self.pool))
    def restore(self, s): self.cls, self.rcls, self.defs, self.order, self.pool = set(s[0]), [set(x) for x in s[1]], dict(s[2]), list(s[3]), list(s[4])

def sort_tables(F):
    n, w = F.n, F.w; tabs = [0] * (n * w)
    for a in range(F.size):
        keys = sorted(tuple((a >> (i * w + j)) & 1 for j in range(w)) for i in range(n))
        for i, kk in enumerate(keys):
            for j in range(w):
                if kk[j]: tabs[i * w + j] |= 1 << a
    return tabs

def unmask_gen(F, m, rng, reps=4000):
    """T = U and V,  U = T or (q1 & q2), V = T or (~q1 & q2): T is the only lost gate."""
    T = m.true
    for rep in range(reps):
        snap = F.snapshot()
        q1, q2 = rng.sample(F.pool, 2)
        ok = True; outs = []
        for pol in (0, 1):
            terms = [m.W] + list(m.lits); const = m.c; cc = m.c ^ 1; first = True
            for X in [m.W] + list(m.lits):
                if X == m.W: jj = 0
                elif first and cc: jj = 1; first = False
                else: jj = 0; first = False
                if rng.random() < 0.5:
                    g = F.add((pol, jj), q1, X); g2 = None if g is None else F.add((0, 0), g, q2)
                else:
                    g = F.add((0, jj), q2, X); g2 = None if g is None else F.add((0, pol), g, q1)
                if g2 is None: ok = False; break
                terms.append(g2)
            if not ok or (cc and first): ok = False; break
            r = S.xor_chain(F, terms, rng)
            if r is None: ok = False; break
            U, c2 = r; const ^= c2
            want = T | ((q1 ^ (F.full if pol else 0)) & q2)
            if (U ^ (F.full if const else 0)) != want: ok = False; break
            outs.append((U, const))
        if ok:
            (U, cu), (Vv, cv) = outs
            Tt = F.add((cu, cv), U, Vv, allow_lost=True); assert Tt == T
            return Tt
        F.restore(snap)
    raise RuntimeError("unmask failed")

def build(n, w, seed, net=None, restr=None):
    rng = random.Random(seed)
    restr = restr or [(k, c) for k in range(n) for c in (0, (1 << w) - 1)]
    F = MF(n, w, restr)
    order = list(range(n * w)); rng.shuffle(order)
    k0 = order[0] // w   # make v1, v2 bits of the same key
    sib = [v for v in order[1:] if v // w == k0][0]; order.remove(sib); order.insert(1, sib)
    P = [F.add('xor', F.var[order[0]], F.var[order[1]], allow_lost=True)]
    for v in order[2:]: P.append(F.add('xor', P[-1], F.var[v], allow_lost=True))
    Q = F.add('xor', P[-1], F.var[order[0]], allow_lost=True)
    S.pool_pick = lambda F_, rng_, k: rng_.sample(F_.pool, k)
    Ps = list(P) + [Q]            # every P dies under some restriction; build survivors U = P xor (survivor)
    N = len(P)
    U = {}
    for rep in range(500):
        a_, b_ = rng.sample(Ps, 2)
        t = F.add(rng.choice(['xor', (0, 0), (0, 1), (1, 0), (1, 1)]), a_, b_)
        if t is not None: base = t; break
    else: raise RuntimeError('base failed')
    surv = [base]; rep_of = {}   # P index -> (U wire, list of survivor wires R with P = U xor sum R)
    def expand(w_):
        return [w_]
    for i in list(range(N)) + ['Q']:
        Pi = Q if i == 'Q' else P[i]
        for rep in range(2000):
            R = rng.choice(surv)
            t = F.add('xor', Pi, R)
            if t is not None: break
            a_, b_ = rng.sample(Ps + surv, 2)
            g = F.add(rng.choice(['xor', (0, 0), (0, 1), (1, 0), (1, 1)]), a_, b_)
            if g is not None and g not in surv: surv.append(g)
        else: raise RuntimeError('U failed')
        surv.append(t); rep_of[i] = (t, R)
    def xorset(*ws):
        c = {}
        for x in ws: c[x] = c.get(x, 0) ^ 1
        return [x for x, b in c.items() if b]
    true = {}
    # v1 = Q xor P_{N-1};  v2 = P_0 xor Q xor P_{N-1};  v_{i+1} = P_i xor P_{i-1}
    def Pw(i): return list(rep_of[i])          # P = U xor R
    def mk(v, parts):
        ws = xorset(*parts)
        W = rep_of[parts_owner[0]][0] if False else None
        return ws
    for v, parts in [(order[0], Pw('Q') + Pw(N - 1)), (order[1], Pw(0) + Pw('Q') + Pw(N - 1))] + \
                    [(order[i + 1], Pw(i) + Pw(i - 1)) for i in range(1, N)]:
        ws = xorset(*parts)
        acc = 0
        for x in ws: acc ^= x
        assert acc == F.var[v]
        W = ws[0]; true[v] = M(W, ws[1:], 0, F.var[v])
    F.pool = list(surv); F.grow = True
    tabs = sort_tables(F)
    K = [[true[i * w + j] for j in range(w)] for i in range(n)]
    for (a, b) in (net or NETS[n]):
        A, Bk = K[a], K[b]
        g = None; ts = [None] * w
        for j in range(w - 1, -1, -1):
            ts[j] = mxor(F, A[j], Bk[j], rng)
            h = mand(F, A[j], neg(F, Bk[j]), rng)
            g = h if g is None else mxor(F, h, mand(F, neg(F, ts[j]), g, rng), rng)
        mn = []; mx = []
        for j in range(w):
            p = mand(F, g, ts[j], rng)
            mx.append(mxor(F, Bk[j], p, rng)); mn.append(mxor(F, A[j], p, rng))
        K[a], K[b] = mn, mx
    outs = []
    for i in range(n):
        for j in range(w):
            m = K[i][j]
            assert m.W ^ (F.full if m.c else 0) ^ (0 if not m.lits else __import__('functools').reduce(lambda x, y: x ^ y, m.lits)) == tabs[i * w + j]
            if i == 0 or i == n - 1: outs.append(unmask_gen(F, m, rng))
            else: outs.append(reveal(F, m, rng))
    return F, outs

def to_circuit(F, outs):
    n, w = F.n, F.w; idx = {0: -1}
    for v in range(F.V): idx[F.var[v]] = v
    gates = []
    for t in F.order:
        op, a, b = F.defs[t]
        op4 = (0, 1, 1, 0) if op == 'xor' else tuple(int((p ^ op[0]) & (q ^ op[1])) for p in (0, 1) for q in (0, 1))
        gates.append((op4, idx[a], idx[b])); idx[t] = F.V + len(gates) - 1
    return {'n': n, 'w': w, 'gates': gates, 'outputs': [idx[o] for o in outs]}

if __name__ == '__main__':
    n, w, s0, s1 = map(int, sys.argv[1:5])
    for seed in range(s0, s1):
        try: F, outs = build(n, w, seed)
        except (RuntimeError, AssertionError) as e: print(seed, 'fail', repr(e), flush=True); continue
        c = to_circuit(F, outs); cols = kf.evaluate(c); assert kf.sort_ok(c, cols)
        res = []
        for k in range(n):
            for val in range(1 << w):
                a, b = kf.loss(c, cols, kf.keyfix(c, cols, k, val)); res.append((a - b, k, val))
        ext = [r for r in res if r[2] in (0, (1 << w) - 1)]
        print(f"seed={seed} gates={len(c['gates'])} N={res[0][0] if False else kf.loss(c, cols, {})[0]} "
              f"max extreme-fix loss={max(ext)} max any-value-fix loss={max(res)} 2w={2*w}", flush=True)
        json.dump(c, open(f'advall_{n}_{w}_{seed}.json', 'w'))
