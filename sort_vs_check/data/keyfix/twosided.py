"""Masked (adversarial) sorter for the restriction  key n-1 := 0^w.
Fam high vars x_0..x_{w-1} = bits of key n-1 (x_0 = MSB); low vars y_{i*w+j} = bit j of key i < n-1.
Every value depending on key n-1 is carried as v xor m, m = xor of y-wires."""
import sys, os, random, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'blockzero'))
from mask import Fam, xor_chain
from sorter import M, mand, mxor, reveal, neg, NETS, pool_pick

class Fam2(Fam):
    """Fam with TWO restrictions of the designated key (the top w vars): x:=0^w (low block) and x:=1^w (top block).
    A gate is 'lost' if its restricted class is trivial/already present under EITHER restriction. op may be
    (i,j) AND with input negations, (i,j,o) with output negation o, or 'xor'."""
    def __init__(self, nx, ny):
        super().__init__(nx, ny)
        self.rcls1 = set()
    def ynorm1(self, t): return self.ynorm((t >> (self.size - self.ysize)) & self.yfull)
    def status(self, t):
        n = self.norm(t)
        if n in self.triv or n in self.cls: return 'old'
        r0 = self.ynorm(t & self.yfull); r1 = self.ynorm1(t)
        if r0 in self.ytriv or r0 in self.rcls or r1 in self.ytriv or r1 in self.rcls1: return 'lost'
        return 'surv'
    def add(self, op, a, b, allow_lost=False):
        assert self.wire_ok(a) and self.wire_ok(b)
        if op == 'xor': t = a ^ b
        else:
            i, j = op[0], op[1]
            t = (a ^ (self.full if i else 0)) & (b ^ (self.full if j else 0))
            if len(op) == 3 and op[2]: t ^= self.full
        st = self.status(t)
        if st == 'old':
            if t not in self.defs and t not in self.var and t not in (0, self.full):
                self.defs[t] = (op, a, b); self.order.append(t)
            return t
        if st == 'lost' and not allow_lost: return None
        self.defs[t] = (op, a, b); self.order.append(t)
        self.cls.add(self.norm(t)); self.gates.append(t)
        if st == 'surv':
            self.rcls.add(self.ynorm(t & self.yfull)); self.rcls1.add(self.ynorm1(t))
        else:
            self.lost.append(t)
            r0 = self.ynorm(t & self.yfull); r1 = self.ynorm1(t)
            if r0 not in self.ytriv: self.rcls.add(r0)
            if r1 not in self.ytriv: self.rcls1.add(r1)
        return t
    def snapshot(self): return super().snapshot() + (set(self.rcls1),)
    def restore(self, s): super().restore(s); self.rcls1 = set(s[6])

def unmask_top(F, m, rng, reps=3000, final_not=0):
    """m masks T with T(x=0)=0: U = T or (s&s2), V = T or (~s&s2), T = U & V (one lost gate)."""
    T = m.true
    for rep in range(reps):
        snap = F.snapshot()
        q1 = pool_pick(F, rng, 1)[0]
        pure = [t for t in F.order + F.var[:F.ny] if all(((t >> (k * F.ysize)) & F.yfull) == (t & F.yfull) for k in range(1, F.size // F.ysize))]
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
            Tt = F.add((cu, cv, final_not), U, Vv, allow_lost=True)
            assert Tt == (T ^ F.full if final_not else T)
            return Tt
        F.restore(snap)
    raise RuntimeError("unmask failed")

import kf
LOSTOK = False

def sort_tables(F, n, w):
    ny = (n - 1) * w; tabs = [0] * (n * w)
    for a in range(F.size):
        keys = [tuple((a >> (i * w + j)) & 1 for j in range(w)) for i in range(n - 1)]
        keys.append(tuple((a >> (ny + j)) & 1 for j in range(w)))
        keys.sort()
        for i, kk in enumerate(keys):
            for j in range(w):
                if kk[j]: tabs[i * w + j] |= 1 << a
    return tabs

def build(n, w, seed, net=None, nmask=2):
    rng = random.Random(seed)
    ny = (n - 1) * w
    F = Fam2(w, ny)
    K = []
    for i in range(n - 1):
        K.append([M(F.y(i * w + j), [], 0, F.y(i * w + j)) for j in range(w)])
    last = []
    import itertools
    pairs = list(itertools.combinations(range(ny), nmask)); rng.shuffle(pairs)
    for j in range(w):
        ls = list(pairs[j % len(pairs)]) if nmask == 2 else rng.sample(range(ny), nmask)
        G = F.add('xor', F.x(j), F.y(ls[0]), allow_lost=True)
        r = G
        for l in ls[1:]:
            r2 = F.add('xor', r, F.y(l)); assert r2 is not None; r = r2
        last.append(M(r, [F.y(l) for l in ls], 0, F.x(j)))
    K.append(last)
    # reserve the restricted non-min outputs so no earlier gate takes their class
    tabs = sort_tables(F, n, w)
    reserved = set()
    for i in range(1, n):
        for j in range(w):
            r = F.ynorm(tabs[i * w + j] & F.yfull)
            if r not in F.ytriv and r not in F.rcls: reserved.add(r)
    reserved1 = set()
    for i in range(n - 1):
        for j in range(w):
            r = F.ynorm1(tabs[i * w + j])
            if r not in F.ytriv and r not in F.rcls1: reserved1.add(r)
    F.rcls |= reserved; F.rcls1 |= reserved1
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
    F.rcls -= reserved; F.rcls1 -= reserved1
    outs = []
    for i in range(n):
        for j in range(w):
            m = K[i][j]
            if i == 0: outs.append(unmask_top(F, m, rng))     # min key: 0 under key n-1 := 0
            elif i == n - 1: outs.append(unmask_top(F, neg(F, m), rng, final_not=1))   # max key: 1 under := 1
            else:
                if not m.lits and m.W in F.var: outs.append(m.W); continue
                outs.append(reveal(F, m, rng, lost_ok=LOSTOK))
    return F, outs

def to_circuit(F, outs, n, w):
    ny = (n - 1) * w
    idx = {0: -1}
    for v in range(ny): idx[F.var[v]] = v
    for j in range(w): idx[F.var[ny + j]] = ny + j
    gates = []
    if any(F.full in (F.defs[t][1], F.defs[t][2]) for t in F.order) or F.full in outs:
        gates.append(((1, 1, 1, 1), -1, -1)); idx[F.full] = n * w
    for t in F.order:
        op, a, b = F.defs[t]
        if op == 'xor': op4 = (0, 1, 1, 0)
        else:
            i, j = op[0], op[1]; o = op[2] if len(op) == 3 else 0
            op4 = tuple(int(((p ^ i) & (q ^ j)) ^ o) for p in (0, 1) for q in (0, 1))
        gates.append((op4, idx[a], idx[b])); idx[t] = n * w + len(gates) - 1
    return {'n': n, 'w': w, 'gates': gates, 'outputs': [idx[o] for o in outs]}

if __name__ == '__main__':
    import time
    n, w, s0, s1 = map(int, sys.argv[1:5]); tmax = float(sys.argv[5]) if len(sys.argv) > 5 else 120
    best = None; t0 = time.time(); nb = nf = 0
    for seed in range(s0, s1):
        if time.time() - t0 > tmax: break
        try: F, outs = build(n, w, seed)
        except (RuntimeError, AssertionError, KeyError) as e: nf += 1; print(seed, 'fail', str(e)[:60], flush=True); continue
        nb += 1
        c = to_circuit(F, outs, n, w)
        cols = kf.evaluate(c); assert kf.sort_ok(c, cols)
        N0 = kf.loss(c, cols, {})[0]
        l0 = N0 - kf.loss(c, cols, kf.keyfix(c, cols, n - 1, 0))[1]
        l1 = N0 - kf.loss(c, cols, kf.keyfix(c, cols, n - 1, (1 << w) - 1))[1]
        print(f"seed={seed} gates={len(c['gates'])} N={N0} loss0={l0} loss1={l1} max={max(l0,l1)} 2w={2*w} 4w-2={4*w-2}", flush=True)
        if best is None or max(l0, l1) < best[0]:
            best = (max(l0, l1), seed, l0, l1); json.dump(c, open(f'two_{n}_{w}_{seed}.json', 'w'))
    print('built', nb, 'failed', nf, 'best', best)
