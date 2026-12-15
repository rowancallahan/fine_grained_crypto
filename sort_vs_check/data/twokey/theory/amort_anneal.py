"""amort_anneal.py n w mode seed secs start slackN
mode: 'S' minimise S = sum_j max_c kill'(lb)   |  'T' maximise #tight layers (any c) then minimise S  |  'W' minimise #layers with best kill' > 4(n-1)
Neutral-drift annealing over sorter circuits: mutate one gate (op/inputs) or an output pointer, keep if the circuit still sorts
(bit-parallel truth tables), constraint N(S) <= Nbest_known + slackN (N counts all gate classes incl. dead gates)."""
import sys, random, time, json, copy, math
from amort_lib import *
n, w = int(sys.argv[1]), int(sys.argv[2]); mode = sys.argv[3]; seed = int(sys.argv[4]); secs = float(sys.argv[5])
start = sys.argv[6] if len(sys.argv) > 6 else 'xor'; slackN = int(sys.argv[7]) if len(sys.argv) > 7 else 4
rng = random.Random(seed); V = n * w; R = 1 << V; FULL = (1 << R) - 1
def tt_inputs():
    T = []
    for v in range(V):
        t = 0
        for r in range(R):
            if (r >> (V - 1 - v)) & 1: t |= 1 << r
        T.append(t)
    return T
INP = tt_inputs()
def gate_tt(op, A, B):
    out = 0
    for k, (p, q) in enumerate(((0, 0), (0, 1), (1, 0), (1, 1))):
        if op[k]: out |= (A if p else FULL ^ A) & (B if q else FULL ^ B)
    return out
# targets
keys = []
for r in range(R): keys.append(sorted(((r >> ((n - 1 - i) * w)) & ((1 << w) - 1)) for i in range(n)))
TGT = []
for i in range(n):
    for j in range(w):
        t = 0
        for r in range(R):
            if (keys[r][i] >> (w - 1 - j)) & 1: t |= 1 << r
        TGT.append(t)
def sorts(c):
    T = list(INP)
    for op, a, b in c['gates']:
        T.append(gate_tt(op, T[a] if a >= 0 else 0, T[b] if b >= 0 else 0))
    return all(T[o] == t for o, t in zip(c['outputs'], TGT))
def init():
    if start == 'plain' and os.path.exists(os.path.join(BASE, 'doubling/plain_%d_%d.json' % (n, w))): return load(os.path.join(BASE, 'doubling/plain_%d_%d.json' % (n, w)))
    return build(n, w, start)
OPS = [(a, b, c_, d) for a in (0, 1) for b in (0, 1) for c_ in (0, 1) for d in (0, 1)]
def mutate(c):
    c = {'n': n, 'w': w, 'gates': list(c['gates']), 'outputs': list(c['outputs'])}
    r = rng.random(); G = len(c['gates'])
    if r < 0.1:
        k = rng.randrange(len(c['outputs'])); c['outputs'][k] = rng.randrange(V + G)
    else:
        g = rng.randrange(G); op, a, b = c['gates'][g]; r2 = rng.random()
        if r2 < 0.3: op = rng.choice(OPS)
        elif r2 < 0.65: a = rng.randrange(V + g)
        else: b = rng.randrange(V + g)
        c['gates'][g] = (op, a, b)
    return c
def score(c):
    F = Fam(c); 
    if F.N > (best_known(n, w, 0)[0] or 0) + slackN: return None
    F, rows = layer_table(c, 1, F=F); s = summarize(F, rows)
    tight = sum(1 for r in rows if any(r['tight'])); thr = 4 * (n - 1)
    nweak = sum(1 for b in s['bestkp'] if b <= thr)
    if mode == 'S': val = s['S']
    elif mode == 'T': val = -8 * tight + s['S']
    else: val = -8 * nweak + s['S']
    return val, dict(N=F.N, tight=tight, weak=nweak, S=s['S'], bestkp=s['bestkp'], kill=[r['kill'] for r in rows], RC=[r['RC'] for r in rows])
cur = init(); assert sorts(cur), 'start does not sort'
cs = score(cur) or (10**9, {}); best = (cs, cur); t0 = time.time(); it = 0; acc = 0; T0 = 3.0
while time.time() - t0 < secs:
    it += 1; m = mutate(cur)
    if not sorts(m): continue
    try: sm = score(m)
    except Exception: continue
    if sm is None: continue
    T = T0 * (1 - (time.time() - t0) / secs) + 0.05
    if sm[0] <= cs[0] or rng.random() < math.exp(-(sm[0] - cs[0]) / T):
        cur, cs = m, sm; acc += 1
        if cs[0] < best[0][0]: best = (cs, cur); print(f"[{time.time()-t0:.0f}s it={it}] val={cs[0]} {cs[1]}", flush=True)
print(f"FINAL n={n} w={w} mode={mode} seed={seed} it={it} acc={acc} N_best_known={best_known(n,w)} val={best[0][0]} {best[0][1]}")
json.dump(best[1], open(f'/tmp/claude-0/s/485910380405/scratchpad/am/anneal_{n}_{w}_{mode}_{seed}.json', 'w'))
