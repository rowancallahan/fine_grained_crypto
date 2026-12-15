"""(1b) annealing over sorter circuits minimising (M, |gates|).  All moves are function-preserving on every OUTPUT table (so sorting stays exact):
  alt   : re-derive a random gate's table from a random (op, a', b') over earlier wires (found by random sampling / xor lookup); 
  pad   : o(a,.) -> o(h,.), h = (a^p)^p  (adds class a^p to S)
  dedup : redirect users of a gate whose table equals an earlier wire to that wire (drops gate)
usage: m3_sa.py seed_file secs seed out_prefix"""
import sys, os, random, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from m3lib import *
src, secs, seed, outp = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
rnd = random.Random(seed)
C, ctx = load(src); XOR = (0, 1, 1, 0)
def cost(D):
    T = tables(D, ctx); S = {T[x] for x in D['order']}
    N0, k = kills(ctx, S); return max(k.values()), len(D['order']), T, k
def dedup(D, T):
    first = {0: -1}
    for v in range(ctx.V): first.setdefault(T[v], v)
    ch = False; D = copy(D)
    rep = {}
    for x in D['order']:
        t = T[x]
        if t in first and first[t] != x: rep[x] = first[t]
        else: first.setdefault(t, x)
    if not rep: return D, False
    for x in D['order']:
        op, a, b = D['g'][x]; D['g'][x] = (op, rep.get(a, a), rep.get(b, b))
    D['outputs'] = [rep.get(o, o) for o in D['outputs']]
    return prune(D), True
def move(D, T):
    D = copy(D); order = D['order']; r = rnd.random()
    k = rnd.randrange(len(order)); o = order[k]; op, a, b = D['g'][o]
    earlier = list(range(ctx.V)) + order[:k] + [-1]
    if r < 0.45:   # pad
        side = rnd.randrange(2); inp = (a, b)[side]; p = rnd.choice(earlier)
        if p == inp or p == -1: return None
        gid = D['nextid']; D['nextid'] += 2
        D['g'][gid] = (XOR, inp, p); D['g'][gid + 1] = (XOR, gid, p)
        D['order'] = order[:k] + [gid, gid + 1] + order[k:]
        D['g'][o] = (op, gid + 1, b) if side == 0 else (op, a, gid + 1)
        return prune(D)
    # alt derivation of table T[o]
    t = T[o]; tries = 0
    for _ in range(400):
        a2, b2 = rnd.choice(earlier), rnd.choice(earlier)
        ta, tb = T[a2], T[b2]
        for op2 in itertools.product((0, 1), repeat=4):
            if ctx.apply(op2, ta, tb) == t and (op2, a2, b2) != (op, a, b):
                D['g'][o] = (op2, a2, b2); return prune(D)
    return None
def run():
    cur = copy(C); cm, cs, T, k = cost(cur); best = (cm, cs); bestC = copy(cur); t0 = time.time(); it = 0; temp = 1.0
    hist = {}
    while time.time() - t0 < secs:
        it += 1
        D, _ = dedup(cur, T) if rnd.random() < 0.3 else (cur, 0)
        E = move(D, T) if D is cur else D
        if E is None or E is cur: continue
        E = prune(E)
        if len(E['order']) > 4 * len(C['order']) + 40: continue
        m, s, T2, k2 = cost(E)
        d = (m - cm) * 20 + (s - cs) * 0.05
        if d <= 0 or rnd.random() < pow(2.718, -d / temp):
            cur, cm, cs, T = E, m, s, T2
            if (m, s) < best: best = (m, s); bestC = copy(cur)
            hist[m] = hist.get(m, 0) + 1
        temp = max(0.15, 1.0 - (time.time() - t0) / secs)
    return best, bestC, it
best, B, it = run()
T = tables(B, ctx); ok = is_sort(B, ctx, T) and sl_ok(B, ctx)
S = members(B, ctx, T); N0, k = kills(ctx, S)
print(os.path.basename(src), 'seed', seed, 'iters', it, 'best (M,gates)', best, 'N', N0, 'kills', [k[(i, c)] for i in range(3) for c in (0, 1)], 'verified', ok, flush=True)
if ok: to_json(B, ctx, f'{outp}_{seed}.json')
