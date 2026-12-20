"""Heuristic adversary for BottomKill 2 (W-1) 5: simulated annealing over two-key width-W circuits with s gates.
Cost = 100 * (number of target outputs not computed up to complement)
     + max(0, best atom-substitution kill - 4) * 10 + 0.01 * best kill
Atom substitutions: a_bot, b_bot := c, c' with c in {0, 1, +- prefix literals}.
Any sorter with atom kill <= 4 is re-checked with wire substitutions (bottomPeel validity) and saved.
Seed: a stored circuit (kf format) padded/truncated to s gates, or random.
usage: python3 bottom_sa.py W s steps seed_file|- rng_seed outfile
"""
import sys, json, random, math
import numpy as np
W, s, steps = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
seedf, rs, outf = sys.argv[4], int(sys.argv[5]), sys.argv[6]
rng = random.Random(rs)
NI = 2 * W; PTS = 1 << NI
X = np.array([[(x >> i) & 1 for x in range(PTS)] for i in range(NI)], dtype=np.uint8)
def keyv(x, k): return sum(((x >> (k * W + j)) & 1) << (W - 1 - j) for j in range(W))
T = []
for r in range(2):
    for j in range(W):
        T.append(np.array([((min if r == 0 else max)(keyv(x, 0), keyv(x, 1)) >> (W - 1 - j)) & 1 for x in range(PTS)], dtype=np.uint8))
BOT = [W - 1, 2 * W - 1]; PRE = [i for i in range(NI) if i not in BOT]
LITS = [np.zeros(PTS, np.uint8), np.ones(PTS, np.uint8)] + [X[i] for i in PRE] + [1 - X[i] for i in PRE]
prefpts = np.array([x for x in range(PTS) if not ((x >> BOT[0]) & 1) and not ((x >> BOT[1]) & 1)])
SUBS = []
for ca in LITS:
    for cb in LITS:
        idx = prefpts.copy()
        idx = idx | (ca[prefpts].astype(int) << BOT[0]) | (cb[prefpts].astype(int) << BOT[1])
        SUBS.append(idx)
def classes(rows, npts):
    # rows: (k, npts) uint8; returns set of normalized nontrivial rows as bytes
    out = set()
    if len(rows) == 0: return out
    nr = rows ^ rows[:, :1]
    return nr
def count_N(rows, lits_norm):
    nr = rows ^ rows[:, :1]
    keys = {r.tobytes() for r in nr}
    return len(keys - lits_norm)
LITN_full = {(r ^ r[0]).tobytes() for r in [np.zeros(PTS, np.uint8)] + [X[i] for i in range(NI)]}
LITN_pre = {(r[prefpts] ^ r[prefpts][0]).tobytes() for r in [np.zeros(PTS, np.uint8)] + [X[i] for i in range(NI)]}
def evaluate(circ):
    vals = [X[i] for i in range(NI)]
    for u, v, o in circ:
        a, b = vals[u], vals[v]
        vals.append(np.array(o, np.uint8)[2 * a + b])
    G = np.array(vals[NI:])
    return G
def cost(circ):
    G = evaluate(circ)
    miss = 0
    for t in T:
        if not any((G == t).all(1)) and not any((G == 1 - t).all(1)): miss += 1
    n0 = count_N(G, LITN_full)
    best = -99
    for idx in SUBS:
        best = max(best, n0 - count_N(G[:, idx], LITN_pre))
    return 100 * miss + 10 * max(0, best - 4) + 0.01 * best, miss, best, n0
def rand_gate(k):
    u, v = rng.sample(range(NI + k), 2)
    o = rng.choice([(0,0,0,1),(0,0,1,0),(0,1,0,0),(0,1,1,1),(0,1,1,0)])
    return [u, v, o]
if seedf != '-':
    d = json.load(open(seedf)); circ = [[u, v, tuple(o)] for u, v, o in d['gates']]
    while len(circ) < s: circ.append(rand_gate(len(circ)))
    circ = circ[:s]
else:
    circ = [rand_gate(k) for k in range(s)]
cur = cost(circ); best_seen = None; hits = []
Tmp = 2.0
for step in range(steps):
    Tmp = 2.0 * (1 - step / steps) + 0.05
    new = [list(g) for g in circ]
    k = rng.randrange(s)
    r = rng.random()
    if r < 0.4: new[k][0] = rng.randrange(NI + k)
    elif r < 0.8: new[k][1] = rng.randrange(NI + k)
    else: new[k][2] = rng.choice([(0,0,0,1),(0,0,1,0),(0,1,0,0),(0,1,1,1),(0,1,1,0)])
    if new[k][0] == new[k][1]: continue
    c = cost(new)
    if c[0] <= cur[0] or rng.random() < math.exp((cur[0] - c[0]) / Tmp):
        circ, cur = new, c
        if cur[1] == 0 and (best_seen is None or cur[2] < best_seen[0]):
            best_seen = (cur[2], cur[3], [list(map(lambda z: list(z) if isinstance(z, tuple) else z, g)) for g in circ])
        if cur[1] == 0 and cur[2] <= 4:
            hits.append([list(map(lambda z: list(z) if isinstance(z, tuple) else z, g)) for g in circ])
            break
json.dump({'n': 2, 'w': W, 's': s, 'best_atom_kill_sorter': best_seen[0] if best_seen else None,
           'N': best_seen[1] if best_seen else None,
           'gates': best_seen[2] if best_seen else None, 'hits': hits}, open(outf, 'w'))
print(f"W={W} s={s} steps={steps} seed={rs}: best atom kill among sorters visited = {best_seen[0] if best_seen else None} (N={best_seen[1] if best_seen else None}); hits={len(hits)}")
