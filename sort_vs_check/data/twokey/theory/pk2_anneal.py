"""pk2_anneal.py n w start seed secs [spare] [lam]: anneal circuits minimising max_{k,c} rl (exact sorter outputs as wires).
Soft constraint: lam*Hamming distance of outputs to nearest wire class; only dist=0 states recorded. start in count|cmp|rand|file.json"""
import sys, random, time, math, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pk2_lib as L, pk2_build as PB
n, w, start, seed, secs = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), float(sys.argv[5])
spare = int(sys.argv[6]) if len(sys.argv) > 6 else 10; lam = float(sys.argv[7]) if len(sys.argv) > 7 else 3.0
T0 = float(sys.argv[8]) if len(sys.argv) > 8 else 0.5
rng = random.Random(seed); C = L.Ctx(n, w); V = C.V; FULL = C.FULL; S = C.S
OPS = [(a, b, c, d) for a in (0, 1) for b in (0, 1) for c in (0, 1) for d in (0, 1)]
OPSNT = [o for o in OPS if o not in ((0,0,0,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(0,1,0,1),(1,0,1,0))]
if start == 'count': g, _ = PB.counting_sorter(n, w)
elif start == 'cmp': g, _ = PB.cmp_net_sorter(n, w)
elif start == 'rand': g = []
else:
    nn, ww, gg, _ = L.load(start); g = gg
g = list(g)
if start == 'rand':
    for i in range(60): g.append((rng.choice(OPSNT), rng.randrange(V + i), rng.randrange(V + i)))
for i in range(spare):
    k = V + len(g); g.append((PB.XOR, rng.randrange(V), rng.randrange(V)))
pc = lambda x: bin(x).count('1')
def cost(g):
    T = C.tables(g)
    cls = {}
    for i, t in enumerate(T): cls.setdefault(C.canon(t), i)
    keys = list(cls)
    dist = 0; outs = []
    for f in C.F:
        best = None; bi = None
        fc = C.canon(f)
        if fc in cls: outs.append(cls[fc]); continue
        bd = 10**9
        for c in keys:
            d = min(pc(c ^ f), pc(c ^ f ^ FULL))
            if d < bd: bd = d; bi = cls[c]
        dist += bd; outs.append(bi)
    need = C.cone(g, outs)
    r = C.rls(T, need)
    m = max(r)
    return lam * dist + m + 0.05 * sum(r) / len(r) + 0.01 * len(need), dist, m, r, len(need)
def mutate(g):
    g = list(g); G = len(g); i = rng.randrange(G); op, a, b = g[i]; r = rng.random()
    if r < 0.3: op = rng.choice(OPSNT)
    elif r < 0.65: a = rng.randrange(V + i)
    elif r < 0.95: b = rng.randrange(V + i)
    else:
        j = rng.randrange(G); g[i], g[j] = g[j], g[i]  # swap order may break refs -> reject below
        return g if all(x < V + k for k, (_, p, q) in enumerate(g) for x in (p, q)) else None
    g[i] = (op, a, b); return g
cur = g; cc, cd, cm, cr, cn = cost(cur); best = None; t0 = time.time(); it = 0
print('start', cd, cm, cn, flush=True)
bestm = 10**9
while time.time() - t0 < secs:
    it += 1; m = mutate(cur)
    if m is None: continue
    c = cost(m)
    temp = T0 * (1 - (time.time() - t0) / secs) + 0.05
    if c[0] <= cc or rng.random() < math.exp(-(c[0] - cc) / temp):
        cur, cc, cd, cm, cr, cn = m, *c
        if cd == 0 and cm < bestm:
            bestm = cm; best = (list(cur), cr, cn)
            print(f"[{time.time()-t0:.0f}s it={it}] maxrl={cm} rl={cr} cone={cn}", flush=True)
if best:
    out = f"pk2_out/{n}_{w}_{start.split('/')[-1]}_{seed}_{bestm}.json"; os.makedirs('pk2_out', exist_ok=True)
    json.dump(dict(n=n, w=w, gates=[[list(o), a, b] for o, a, b in best[0]], maxrl=bestm, rl=best[1]), open(out, 'w'))
print('final', bestm, 'it', it)
