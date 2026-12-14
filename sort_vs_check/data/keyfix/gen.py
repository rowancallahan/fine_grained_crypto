"""Budgeted masked sorter robust to all 2n extreme key fixings.
usage: python3 gen.py n w seed0 seed1 [slack] [tlimit]
Intermediate (non-output) classes may die under a restriction only while that restriction's loss counter <= w+slack;
outputs (min bits die under key:=0, max bits under key:=1) add w more."""
import sys, os, random, json, time
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'blockzero'))
import sorter as S
from sorter import M, mand, mxor, reveal, neg, NETS
import kf
from kadv_all import MF as _MF, sort_tables, to_circuit

class MF(_MF):
    def __init__(self, n, w, restr, cap):
        super().__init__(n, w, restr)
        self.cap = cap; self.strict = False; self.loss = [0] * len(self.sels); self.N = 0; self.log = []
    def add(self, op, a, b, allow_lost=False):
        assert self.wire_ok(a) and self.wire_ok(b)
        if op == 'xor': t = a ^ b
        else:
            i, j = op; t = (a ^ (self.full if i else 0)) & (b ^ (self.full if j else 0))
        isold = self.norm(t) in self.triv or self.norm(t) in self.cls
        if not isold:
            keys = self.rkeys(t)
            lost = [key in self.rtriv[r] or key in self.rcls[r] for r, key in enumerate(keys)]
            if not allow_lost and any(l and self.loss[r] + 1 > (self.loss[r] if self.strict else self.cap) for r, l in enumerate(lost)): return None
        if t not in self.defs and t not in self.var and t not in (0, self.full):
            self.defs[t] = (op, a, b); self.order.append(t)
        if not isold:
            self.cls.add(self.norm(t)); self.N += 1
            for r, key in enumerate(keys):
                if lost[r]: self.loss[r] += 1
                else: self.rcls[r].add(key)
            if self.grow and not any(lost): self.pool.append(t)
        return t
    def snapshot(self): return (super().snapshot(), list(self.loss), self.N)
    def restore(self, s): super().restore(s[0]); self.loss = list(s[1]); self.N = s[2]

def wrap(fn):
    def f(F, *a, **k):
        F.strict = True
        try: return fn(F, *a, **k)
        except RuntimeError: pass
        finally: F.strict = False
        return fn(F, *a, **k)
    return f
mand0, mxor0 = S.mand, S.mxor
NLIN = 30

def build(n, w, seed, slack=0, interleave=True, tl=1e9):
    rng = random.Random(seed)
    restr = [(k, c) for k in range(n) for c in (0, (1 << w) - 1)]
    F = MF(n, w, restr, w + slack)
    V = n * w
    # chain order: first two vars same key; then round-robin over keys
    kl = list(range(n)); rng.shuffle(kl)
    bits = {k: rng.sample(range(w), w) for k in range(n)}
    order = [kl[0] * w + bits[kl[0]].pop(), kl[0] * w + bits[kl[0]].pop()]
    while any(bits.values()):
        for k in kl:
            if bits[k]: order.append(k * w + bits[k].pop())
    if not interleave: pass
    P = [F.add('xor', F.var[order[0]], F.var[order[1]], allow_lost=True)]
    for v in order[2:]: P.append(F.add('xor', P[-1], F.var[v], allow_lost=True))
    Q = F.add('xor', P[-1], F.var[order[0]], allow_lost=True)
    global mand, mxor
    mand = wrap(mand0); mxor = wrap(mxor0)
    S.pool_pick = lambda F_, rng_, k: rng_.sample(F_.pool, k)
    true = {}
    true[order[0]] = M(Q, [P[-1]], 0, F.var[order[0]])
    true[order[1]] = M(P[0], [Q, P[-1]], 0, F.var[order[1]])
    for i in range(1, len(P)):
        true[order[i + 1]] = M(P[i], [P[i - 1]], 0, F.var[order[i + 1]])
    F.pool = [p for p in P[1:]] ; F.grow = True
    base = [p for p in P] + [Q]
    F.strict = True
    for rep in range(NLIN * 20):
        if len(F.pool) >= NLIN + len(P): break
        a_, b_ = rng.sample(base + F.pool, 2)
        F.add('xor', a_, b_)      # pool grows automatically on a loss-free new class
    F.strict = False
    F.basecap = F.cap
    tabs = sort_tables(F)
    Kk = [[true[i * w + j] for j in range(w)] for i in range(n)]
    for (a, b) in NETS[n]:
        A, Bk = Kk[a], Kk[b]
        g = None; ts = [None] * w
        for j in range(w - 1, -1, -1):
            ts[j] = mxor(F, A[j], Bk[j], rng)
            h = mand(F, A[j], neg(F, Bk[j]), rng)
            g = h if g is None else mxor(F, h, mand(F, neg(F, ts[j]), g, rng), rng)
        mn = []; mx = []
        for j in range(w):
            p = mand(F, g, ts[j], rng)
            mx.append(mxor(F, Bk[j], p, rng)); mn.append(mxor(F, A[j], p, rng))
        Kk[a], Kk[b] = mn, mx
    F.cap = 10 ** 9   # outputs
    outs = []
    import kadv_all as KA
    KA.S = S
    for i in range(n):
        for j in range(w):
            m = Kk[i][j]
            if i == 0 or i == n - 1: outs.append(KA.unmask_gen(F, m, rng))
            else: outs.append(reveal(F, m, rng))
    return F, outs

if __name__ == '__main__':
    n, w, s0, s1 = map(int, sys.argv[1:5])
    slack = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    for seed in range(s0, s1):
        t0 = time.time()
        try: F, outs = build(n, w, seed, slack)
        except (RuntimeError, AssertionError, ValueError) as e: print(seed, "fail", repr(e), flush=True); continue
        c = to_circuit(F, outs); cols = kf.evaluate(c); assert kf.sort_ok(c, cols)
        res = []
        for k in range(n):
            for val in (0, (1 << w) - 1):
                a, b = kf.loss(c, cols, kf.keyfix(c, cols, k, val)); res.append(a - b)
        print(f"seed={seed} gates={len(c['gates'])} losses={res} max={max(res)} min={min(res)} 2w={2*w} t={time.time()-t0:.1f}", flush=True)
        json.dump(c, open(f'gen_{n}_{w}_{slack}_{seed}.json', 'w'))
