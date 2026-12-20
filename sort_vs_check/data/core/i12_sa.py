"""Stress test of the two-key per-level inequalities on circuits found by annealing.
Levels j = 0 (bottom) .. W-1 (top); psi_j zeroes all bits below level j.
A class f (distinct normalized nontrivial gate function) is counted at level j if f o psi_j is nontrivial and depends on level j.
m(f) = number of levels counting f; private_j = #classes counted only at j; multi = #classes with m >= 2.
(I1): private_j >= 4 for every non-top level j.
(I2): multi >= #{non-top j : private_j == 4}.
Objective MODE=I1: minimise min_{non-top j} private_j among sorters (violation: <= 3).
Objective MODE=I2: minimise multi - #deficit levels among sorters (violation: < 0).
usage: python3 i12_sa.py W s steps seed_file|- rng MODE outfile
"""
import sys, json, random, math
import numpy as np
W, s, steps = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
seedf, rs, MODE, outf = sys.argv[4], int(sys.argv[5]), sys.argv[6], sys.argv[7]
rng = random.Random(rs)
NI = 2 * W; PTS = 1 << NI
pts = np.arange(PTS)
X = np.array([(pts >> i) & 1 for i in range(NI)], dtype=np.uint8)
def keyv(x, k): return sum(((x >> (k * W + j)) & 1) << (W - 1 - j) for j in range(W))
T = []
for r in range(2):
    for j in range(W):
        T.append(np.array([((min if r == 0 else max)(keyv(x, 0), keyv(x, 1)) >> (W - 1 - j)) & 1 for x in range(PTS)], dtype=np.uint8))
def lvl_bits(j): return [k * W + (W - 1 - j) for k in range(2)]
PSI = []
for j in range(W):
    low = sum(1 << b for jj in range(j) for b in lvl_bits(jj))
    PSI.append(pts & ~low)
FLIP = {b: pts ^ (1 << b) for b in range(NI)}
TRIV = {bytes(np.zeros(PTS, np.uint8))} | {bytes(X[i] ^ X[i][0]) for i in range(NI)}
OPS = [(0,0,0,1),(0,0,1,0),(0,1,0,0),(0,1,1,1),(0,1,1,0)]
def evaluate(circ):
    vals = [X[i] for i in range(NI)]
    for u, v, o in circ:
        vals.append(np.array(o, np.uint8)[2 * vals[u] + vals[v]])
    return np.array(vals[NI:])
def metrics(circ):
    G = evaluate(circ)
    miss = sum(1 for t in T if not ((G == t).all(1).any() or (G == 1 - t).all(1).any()))
    Gn = G ^ G[:, :1]
    keys = {}
    for r in Gn:
        b = r.tobytes()
        if b not in TRIV and b not in keys: keys[b] = r
    F = np.array(list(keys.values())) if keys else np.zeros((0, PTS), np.uint8)
    cnt = np.zeros((len(F), W), bool)
    for j in range(W):
        Gj = F[:, PSI[j]]
        dep = np.zeros(len(F), bool)
        for b in lvl_bits(j):
            dep |= (Gj != Gj[:, FLIP[b]]).any(1)
        Gjn = Gj ^ Gj[:, :1]
        nontriv = np.array([r.tobytes() not in TRIV for r in Gjn], bool) if len(F) else np.zeros(0, bool)
        cnt[:, j] = dep & nontriv
    m = cnt.sum(1)
    priv = [int(((m == 1) & cnt[:, j]).sum()) for j in range(W)]
    multi = int((m >= 2).sum())
    return miss, priv, multi, len(F)
def cost(circ):
    miss, priv, multi, N = metrics(circ)
    nontop = priv[:W - 1]
    if MODE == 'I1':
        obj = min(nontop)
    else:
        obj = multi - sum(1 for p in nontop if p == 4)
    return 100 * miss + obj + 0.001 * N, miss, priv, multi, N
def rand_gate(k):
    u, v = rng.sample(range(NI + k), 2)
    return [u, v, rng.choice(OPS)]
if seedf != '-':
    d = json.load(open(seedf)); circ = [[g[0], g[1], tuple(g[2])] if not isinstance(g[0], list) else [g[1], g[2], tuple(g[0])] for g in d['gates']]
    while len(circ) < s: circ.append(rand_gate(len(circ)))
    circ = circ[:s]
else:
    circ = [rand_gate(k) for k in range(s)]
cur = cost(circ); best = None; hit = None
for step in range(steps):
    Tmp = 1.0 * (1 - step / steps) + 0.05
    new = [list(g) for g in circ]
    k = rng.randrange(s); r = rng.random()
    if r < 0.4: new[k][0] = rng.randrange(NI + k)
    elif r < 0.8: new[k][1] = rng.randrange(NI + k)
    else: new[k][2] = rng.choice(OPS)
    if new[k][0] == new[k][1]: continue
    c = cost(new)
    if c[0] <= cur[0] or rng.random() < math.exp((cur[0] - c[0]) / Tmp):
        circ, cur = new, c
        if cur[1] == 0:
            val = min(cur[2][:W - 1]) if MODE == 'I1' else cur[3] - sum(1 for p in cur[2][:W - 1] if p == 4)
            if best is None or val < best[0]:
                best = (val, cur[2], cur[3], cur[4], [[g[0], g[1], list(g[2])] for g in circ])
            if (MODE == 'I1' and val <= 3) or (MODE == 'I2' and val < 0):
                hit = best; break
json.dump({'W': W, 's': s, 'mode': MODE, 'best': best, 'violation': hit is not None}, open(outf, 'w'))
print(f"W={W} s={s} mode={MODE} seed={rs}: best objective among sorters {best[0] if best else None} "
      f"(private {best[1] if best else None}, multi {best[2] if best else None}, N {best[3] if best else None}); violation={hit is not None}")
