"""anneal_n.py n w seed secs start slackN : neutral-drift annealing minimising N = #distinct non-trivial gate classes
(up to complement; constants and input literals trivial).  Same mutation moves as theory/amort_anneal.py.  Saves hits with N<=thr."""
import sys, os, random, time, json, math
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'theory'))
from amort_lib import build, load, BASE
n, w, seed, secs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
start = sys.argv[5] if len(sys.argv) > 5 else 'xor'; slackN = int(sys.argv[6]) if len(sys.argv) > 6 else 4
thr = int(sys.argv[7]) if len(sys.argv) > 7 else 0
rng = random.Random(seed); V = n * w; R = 1 << V; FULL = (1 << R) - 1
INP = []
for v in range(V):
    t = 0
    for r in range(R):
        if (r >> (V - 1 - v)) & 1: t |= 1 << r
    INP.append(t)
def gate_tt(op, A, B):
    out = 0
    for k, (p, q) in enumerate(((0, 0), (0, 1), (1, 0), (1, 1))):
        if op[k]: out |= (A if p else FULL ^ A) & (B if q else FULL ^ B)
    return out
TGT = []
for i in range(n):
    for j in range(w):
        t = 0
        for r in range(R):
            ks = sorted(((r >> ((n - 1 - q) * w)) & ((1 << w) - 1)) for q in range(n))
            if (ks[i] >> (w - 1 - j)) & 1: t |= 1 << r
        TGT.append(t)
TRIV = {0, FULL}
for t in INP: TRIV.add(t); TRIV.add(FULL ^ t)
def evalc(c):
    T = list(INP)
    for op, a, b in c['gates']: T.append(gate_tt(op, T[a], T[b]))
    return T
def sorts(T, c): return all(T[o] == t for o, t in zip(c['outputs'], TGT))
def ncls(T): return len({min(t, FULL ^ t) for t in T[V:]} - TRIV)
OPS = [(a, b, c_, d) for a in (0, 1) for b in (0, 1) for c_ in (0, 1) for d in (0, 1)]
def mutate(c):
    c = {'n': n, 'w': w, 'gates': list(c['gates']), 'outputs': list(c['outputs'])}
    G = len(c['gates'])
    if rng.random() < 0.1: c['outputs'][rng.randrange(len(c['outputs']))] = rng.randrange(V + G)
    else:
        g = rng.randrange(G); op, a, b = c['gates'][g]; r2 = rng.random()
        if r2 < 0.3: op = rng.choice(OPS)
        elif r2 < 0.65: a = rng.randrange(V + g)
        else: b = rng.randrange(V + g)
        c['gates'][g] = (op, a, b)
    return c
cur = build(n, w, start); T = evalc(cur); assert sorts(T, cur); cN = ncls(T); best = cN
t0 = time.time(); it = 0; T0 = 1.0; hits = 0
while time.time() - t0 < secs:
    it += 1; m = mutate(cur); Tm = evalc(m)
    if not sorts(Tm, m): continue
    N = ncls(Tm)
    if N > cN + slackN: continue
    temp = T0 * (1 - (time.time() - t0) / secs) + 0.05
    if N <= cN or rng.random() < math.exp(-(N - cN) / temp):
        cur, cN = m, N
        if N < best:
            best = N; print(f"[{time.time()-t0:.0f}s it={it}] N={N}", flush=True)
            if thr and N <= thr: json.dump(m, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), f'hit_{n}_{w}_N{N}_s{seed}.json'), 'w'))
print(f"FINAL n={n} w={w} seed={seed} it={it} best={best}", flush=True)
