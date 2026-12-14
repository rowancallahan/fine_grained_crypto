"""Simulated annealing over n=2 circuits (w bits) minimising max menu kill subject to computing sort(2,w).
Genome: s gates (op 0..15 as 4-bit truth table index (f00,f01,f10,f11) packed, A, B) ; outputs = any wires whose class equals each target class.
usage: ls.py w s iters seed [start: ripple|prefix|rand] [temp]"""
import numpy as np, sys, os, json, random, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import tk, kf

class Eval:
    def __init__(self, w):
        self.w = w; self.V = V = 2 * w; self.R = 1 << V
        x = np.arange(self.R)
        self.inp = np.stack([((x >> (V - 1 - v)) & 1) for v in range(V)]).astype(np.uint8)
        self.items = tk.menu(w)
        flt = os.environ.get('ITEMS')
        if flt: self.items = [i for i in self.items if i['type'] in flt.split(',')]
        self.idx = []
        for it in self.items:
            rho = it['rho']; surv = [v for v in range(V) if v not in rho]; m = len(surv); r = np.arange(1 << m)
            val = {v: (r >> (m - 1 - k)) & 1 for k, v in enumerate(surv)}
            for v, s in rho.items(): val[v] = np.full(1 << m, s[1]) if s[0] == 'c' else val[s[1]] ^ s[2]
            idx = np.zeros(1 << m, dtype=np.int64)
            for v in range(V): idx |= val[v].astype(np.int64) << (V - 1 - v)
            self.idx.append(idx)
        self.pw = [(1 << np.arange(len(i), dtype=np.uint64)).astype(np.uint64) for i in self.idx]
        self.fullmask = [(1 << len(i)) - 1 for i in self.idx]
        self.pw0 = (np.uint64(1) << np.arange(self.R, dtype=np.uint64))
        self.lut = np.array([[ (op >> (3 - (2 * p + q))) & 1 for p in (0, 1) for q in (0, 1)] for op in range(16)], dtype=np.uint8)  # lut[op][2p+q]
        # targets
        T = []
        for j in range(2 * w):
            t = np.zeros(self.R, dtype=np.uint8)
            for xx in range(self.R):
                a = 0; b = 0
                for q in range(w): a = 2 * a + ((xx >> (V - 1 - q)) & 1); b = 2 * b + ((xx >> (V - 1 - w - q)) & 1)
                mn, mx = min(a, b), max(a, b)
                v = mn if j < w else mx
                t[xx] = (v >> (w - 1 - (j % w))) & 1
            T.append(t)
        self.targets = T
        self.tnorm = [self.pack0(t) for t in T]
        self.triv0 = {bytes(self.R // 8 if self.R >= 8 else 1)} | {self.pack0(self.inp[v]) for v in range(V)}
    def pack0(self, t):
        t = np.asarray(t, dtype=np.uint8); t = t ^ t[0]; return np.packbits(t).tobytes()
    def tables(self, ops, A, B):
        s = len(ops); T = np.zeros((self.V + s, self.R), dtype=np.uint8); T[:self.V] = self.inp
        for i in range(s): T[self.V + i] = self.lut[ops[i]][2 * T[A[i]] + T[B[i]]]
        return T
    def score(self, ops, A, B, want_items=False):
        T = self.tables(ops, A, B); V = self.V
        Tn = T ^ T[:, :1]
        pk = np.packbits(Tn[V:], axis=1)
        packs = [r.tobytes() for r in pk]
        cls0 = set(packs) - self.triv0
        have = set(packs) | self.triv0
        missing = sum(1 for t in self.tnorm if t not in have)
        N0 = len(cls0); ks = []
        for k in range(len(self.items)):
            Rk = T[:, self.idx[k]]; Rk = Rk ^ Rk[:, :1]
            pk = np.packbits(Rk, axis=1)
            nk = [r.tobytes() for r in pk]
            triv = set(nk[:V]) | {bytes(len(nk[0]))}
            ks.append(N0 - len(set(nk[V:]) - triv))
        return missing, ks, N0

def anneal(w, s, iters, seed, start='ripple', temp=0.6, log=None):
    E = Eval(w); V = 2 * w; rng = random.Random(seed)
    def lutop(op4): return op4[0] * 8 + op4[1] * 4 + op4[2] * 2 + op4[3]
    if start in ('ripple', 'prefix'):
        c = tk.ripple(w, 0) if start == 'ripple' else tk.prefix_sorter(w)
        ops = [lutop(g[0]) for g in c['gates']]; A = [g[1] for g in c['gates']]; B = [g[2] for g in c['gates']]
        while len(ops) < s:  # pad with random gates
            n = V + len(ops); ops.append(rng.randrange(1, 15)); A.append(rng.randrange(n)); B.append(rng.randrange(n))
        ops, A, B = ops[:s] if s >= len(c['gates']) else ops, A, B
    else:
        ops = [rng.randrange(1, 15) for _ in range(s)]; A = [rng.randrange(V + i) for i in range(s)]; B = [rng.randrange(V + i) for i in range(s)]
    def cost(sc):
        missing, ks, N0 = sc
        return 1000 * missing + 30 * max(ks) + sum(ks) / len(ks)
    cur = E.score(ops, A, B); cc = cost(cur); best = (cc, list(ops), list(A), list(B), cur)
    t0 = time.time()
    for it in range(iters):
        i = rng.randrange(s); old = (ops[i], A[i], B[i])
        r = rng.random()
        if r < 0.3: ops[i] = rng.randrange(1, 15)
        elif r < 0.65: A[i] = rng.randrange(V + i)
        elif r < 0.95: B[i] = rng.randrange(V + i)
        else: A[i] = rng.randrange(V + i); B[i] = rng.randrange(V + i); ops[i] = rng.randrange(1, 15)
        sc = E.score(ops, A, B); nc = cost(sc)
        T = temp * (1 - it / iters) + 0.01
        if nc <= cc or rng.random() < np.exp(-(nc - cc) / (T * 10)):
            cur, cc = sc, nc
            if cc < best[0]: best = (cc, list(ops), list(A), list(B), sc)
        else: ops[i], A[i], B[i] = old
        if log and it % log == 0: print(f'  it={it} cost={cc:.1f} best={best[0]:.1f} missing={best[4][0]} maxk={max(best[4][1])} N0={best[4][2]} t={time.time()-t0:.0f}s', flush=True)
    return best, E

def to_circuit(w, ops, A, B):
    return {'n': 2, 'w': w, 'gates': [(((o >> 3) & 1, (o >> 2) & 1, (o >> 1) & 1, o & 1), a, b) for o, a, b in zip(ops, A, B)], 'outputs': None}

if __name__ == '__main__':
    w, s, iters, seed = map(int, sys.argv[1:5]); start = sys.argv[5] if len(sys.argv) > 5 else 'ripple'
    temp = float(sys.argv[6]) if len(sys.argv) > 6 else 0.6
    best, E = anneal(w, s, iters, seed, start, temp, log=max(1, iters // 10))
    cc, ops, A, B, sc = best
    print('RESULT', json.dumps({'w': w, 's': s, 'seed': seed, 'start': start, 'missing': sc[0], 'maxk': max(sc[1]), 'N0': sc[2], 'ks': sc[1], 'ops': ops, 'A': A, 'B': B}))
