"""Search for two-key sorters of size r_opt + k with small interior exact loss at j = 1.
Layout as data/core/twokey6 (var 2l+k, tt bit 2*va+vb). Moves: replace one gate by an equivalent
2-gate sub-circuit over {its inputs, one other earlier wire} (size +1). Objective: L(C) =
max_c exactLoss(j=1, c) (the Prop lets c be chosen), minimised greedily over random moves.
Usage: inflate.py FILE IDX KMAX TRIES SEED OUT. Final circuits are re-measured in Lean (exe interiorloss)."""
import sys, json, random, itertools
f, idx, KMAX, TRIES, SEED, OUT = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
d = json.load(open(f)); n, w = d['n'], d['w']; gs0 = [tuple(g) for g in d['circuits'][idx]]
R = 1 << n; FULL = (1 << R) - 1
inp = []
for i in range(n):
    t = 0
    for r in range(R):
        if (r >> i) & 1: t |= 1 << r
    inp.append(t)
def gate(tt, x, y):
    nx, ny = FULL ^ x, FULL ^ y; r = 0
    if tt & 1: r |= nx & ny
    if tt & 2: r |= nx & y
    if tt & 4: r |= x & ny
    if tt & 8: r |= x & y
    return r
def evalc(gs):
    T = list(inp)
    for a, b, tt in gs: T.append(gate(tt, T[a], T[b]))
    return T
def tie(j, c):
    M = 0
    for r in range(R):
        if ((r >> 2 * j) & 1) == c and ((r >> (2 * j + 1)) & 1) == c: M |= 1 << r
    return M
MASK = {c: tie(1, c) for c in (0, 1)}
def classes(T, M):
    U = [min(x & M, (FULL ^ x) & M) for x in T]
    I = set(U[:n]); return len({x for x in U[n:] if x != 0 and x not in I})
def loss(gs):
    T = evalc(gs); full = classes(T, FULL)
    return max(full - classes(T, MASK[c]) for c in (0, 1)), full
def outputs_ok(gs, ref):      # every reference output table present up to complement
    T = evalc(gs); S = {min(x, FULL ^ x) for x in T}
    return all(min(x, FULL ^ x) in S for x in ref)
REF = [x for x in evalc(gs0)[n:]]   # all original gate functions (outputs among them)
T0 = evalc(gs0)
def outs_of(gs):
    return [x for x in evalc(gs)]
OUTF = None
MODE = __import__('os').environ.get('MODE', 'local')
def move(gs, rng):
    if MODE == 'chain' or (MODE == 'mix' and rng.random() < 0.5):
        N = n + len(gs); x = rng.randrange(N); y = rng.randrange(N)
        if x == y: return None
        return gs + [(x, y, rng.choice((6, 8, 14, 2, 4)))]
    return move_local(gs, rng)
def move_local(gs, rng):
    T = evalc(gs); k = rng.randrange(len(gs)); a, b, tt = gs[k]; g = n + k
    target = T[g]
    z = rng.randrange(g)                      # an earlier wire
    cand = []
    for x1, x2 in itertools.permutations([a, b, z], 2):
        for f1 in range(16):
            t = gate(f1, T[x1], T[x2])
            for x3 in (a, b, z):
                for f2 in range(16):
                    if gate(f2, t, T[x3]) == target and len({x1, x2, x3}) >= 2:
                        cand.append((x1, x2, f1, x3, f2))
    cand = [c for c in cand if not (c[0] in (a, b) and c[1] in (a, b) and c[3] in (a, b))] or cand
    if not cand: return None
    x1, x2, f1, x3, f2 = rng.choice(cand)
    # insert new gate t at position k, shift later indices by one
    def sh(v): return v if v < g else v + 1
    new = gs[:k] + [(x1, x2, f1), (g, x3, f2)] + [(sh(p), sh(q), u) for p, q, u in gs[k + 1:]]
    return new
rng = random.Random(SEED)
best = list(gs0); L0, F0 = loss(best)
res = [{'k': 0, 'size': len(best), 'loss': L0, 'classes': F0, 'gates': best}]
cur = best
for k in range(1, KMAX + 1):
    top = None
    for _ in range(TRIES):
        c = move(cur, rng)
        if c is None: continue
        L, F = loss(c)
        key = (L, -F, rng.random())
        if top is None or key < top[0]: top = (key, c, L, F)
    cur = top[1]
    res.append({'k': k, 'size': len(cur), 'loss': top[2], 'classes': top[3], 'gates': cur})
    print(k, len(cur), 'loss', top[2], 'classes', top[3], flush=True)
json.dump({'n': n, 'w': w, 'src': f, 'idx': idx, 'steps': [{x: r[x] for x in ('k', 'size', 'loss', 'classes')} for r in res],
           'circuits': [r['gates'] for r in res]}, open(OUT, 'w'))
