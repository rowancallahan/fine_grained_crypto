"""pk2_aff.py n w startjson seed secs [spare] [lam] [T0]: anneal with ALL affine functions free operands.
Operand: x>=0 gate index; x<0 affine mask -(x+1) (bitmask over V vars; 0 -> const).  Only non-affine non-output classes of the live cone count."""
import sys, random, time, math, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pk2_lib as L
n, w, start, seed, secs = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), float(sys.argv[5])
spare = int(sys.argv[6]) if len(sys.argv) > 6 else 6; lam = float(sys.argv[7]) if len(sys.argv) > 7 else 3.0
T0 = float(sys.argv[8]) if len(sys.argv) > 8 else 0.3
rng = random.Random(seed); C = L.Ctx(n, w); V = C.V; FULL = C.FULL
AFF = [0] * (1 << V)
for m in range(1 << V):
    t = 0
    for v in range(V):
        if (m >> v) & 1: t ^= C.vt[v]
    AFF[m] = t
AFFC = {C.canon(t) for t in AFF}
OPS = [(a, b, c, d) for a in (0, 1) for b in (0, 1) for c in (0, 1) for d in (0, 1)]
OPSNT = [o for o in OPS if o not in ((0,0,0,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(0,1,0,1),(1,0,1,0))]
nn, ww, g0, _ = L.load(start)
prog = []
for op, a, b in g0:
    f = lambda x: -(1 << x) - 1 if x < V else x - V
    prog.append((op, f(a), f(b)))
for i in range(spare): prog.append((rng.choice(OPSNT), -(rng.randrange(1 << V)) - 1, -(rng.randrange(1 << V)) - 1))
pc = lambda x: bin(x).count('1')
def tabs(prog):
    T = []
    for op, a, b in prog:
        A = AFF[-a - 1] if a < 0 else T[a]; B = AFF[-b - 1] if b < 0 else T[b]
        T.append(C.gate(op, A, B))
    return T
def cost(prog):
    T = tabs(prog); cls = {}
    for i, t in enumerate(T): cls.setdefault(C.canon(t), i)
    keys = list(cls); dist = 0; outs = []
    for f in C.F:
        fc = C.canon(f)
        if fc in cls: outs.append(cls[fc]); continue
        bd = 10**9; bi = None
        for c in keys:
            d = min(pc(c ^ f), pc(c ^ f ^ FULL))
            if d < bd: bd = d; bi = cls[c]
        dist += bd; outs.append(bi)
    need = set(outs); st = list(outs)
    while st:
        g = st.pop()
        for x in prog[g][1:]:
            if x >= 0 and x not in need: need.add(x); st.append(x)
    seen = {}
    for g in need:
        c = C.canon(T[g])
        if c in AFFC or c in C.Fc: continue
        seen.setdefault(c, T[g])
    E = list(seen.values()); U = [FULL] + C.vt + E; d0 = L.rank(U)
    r = [d0 - L.rank([u & M for u in U]) - w for M in C.masks]
    return lam * dist + max(r) + 0.05 * sum(r) / len(r) + 0.01 * len(E), dist, max(r), r, len(E)
def operand(i):
    if i > 0 and rng.random() < 0.5: return rng.randrange(i)
    m = rng.randrange(1 << V)
    if rng.random() < 0.6: m = (1 << rng.randrange(V)) | (1 << rng.randrange(V)) if rng.random() < 0.5 else (1 << rng.randrange(V))
    return -m - 1
def mutate(p):
    p = list(p); i = rng.randrange(len(p)); op, a, b = p[i]; r = rng.random()
    if r < 0.3: op = rng.choice(OPSNT)
    elif r < 0.65: a = operand(i)
    elif r < 0.95: b = operand(i)
    else:
        if a < 0: a = -(((-a - 1) ^ (1 << rng.randrange(V))) ) - 1
    p[i] = (op, a, b); return p
cur = prog; cc, cd, cm, cr, cn = cost(cur); best = None; bestm = 10**9; t0 = time.time(); it = 0
print('start', cd, cm, cn, flush=True)
while time.time() - t0 < secs:
    it += 1; m = mutate(cur); c = cost(m)
    temp = T0 * (1 - (time.time() - t0) / secs) + 0.03
    if c[0] <= cc or rng.random() < math.exp(-(c[0] - cc) / temp):
        cur, cc, cd, cm, cr, cn = m, *c
        if cd == 0 and cm < bestm:
            bestm = cm; best = (list(cur), cr, cn); print(f"[{time.time()-t0:.0f}s it={it}] maxrl={cm} rl={cr} E={cn}", flush=True)
if best:
    os.makedirs('pk2_out', exist_ok=True)
    out = f"pk2_out/aff_{n}_{w}_{seed}_{bestm}.json"
    json.dump(dict(n=n, w=w, prog=best[0], maxrl=bestm, rl=best[1], note='operand x<0 = affine mask -(x+1) over inputs'), open(out, 'w'))
print('final', bestm, 'it', it)
