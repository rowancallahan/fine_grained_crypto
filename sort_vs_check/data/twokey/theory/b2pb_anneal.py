"""b2pb_anneal.py n w start seed secs [pos]: adversarial anneal over function-preserving rewrites (re-derive a gate from other wire pairs,
insert XOR helper gates) minimising min_{c in 0,1, k=0} per-bit kill'_j (MSB first), tie-break sum.  Prints best circuit JSON path."""
import sys, json, random, copy, time
sys.path.insert(0, '.')
from b2pb_lib import *

def tables(C):
    n, w = C['n'], C['w']; N = n * w; V = N; vw = var_words(max(V, 6)); nw = vw[0].shape[0]
    return sim(C, vw[:N], None)

def evalC(C, ks=(0,), tmax=3):
    best = None; tot = 0; per = []
    for k in ks:
        for c in (0, 1):
            rows = perbit(C, k, c, list(range(C['w'])), 'sem', tmax)
            kp = [r['kp'] for r in rows[1:]]; per.append(kp)
    return per

def score(per, pos=None):
    m = min(min(p) if pos is None else p[pos] for p in per)
    return (m, sum(sum(p) for p in per))

def insert_gate(C, p, a, b, tt):
    N = C['n'] * C['w']; g = copy.deepcopy(C)
    def sh(x): return x + 1 if x >= N + p else x
    for gi in range(len(g['gates'])):
        g['gates'][gi][0] = sh(g['gates'][gi][0]); g['gates'][gi][1] = sh(g['gates'][gi][1])
    g['outputs'] = [sh(x) for x in g['outputs']]
    g['gates'].insert(p, [a, b, tt]); return g

def mutate(C, rnd, T):
    N = C['n'] * C['w']; LV = live(C)
    if rnd.random() < 0.3:
        p = rnd.randrange(len(C['gates']) + 1)
        a = rnd.randrange(N + p); b = rnd.randrange(N + p)
        return insert_gate(C, p, a, b, [0, 1, 1, 0] if rnd.random() < .7 else [rnd.randrange(2) for _ in range(4)])
    gi = rnd.choice(LV); tgt = T[N + gi]
    g = copy.deepcopy(C)
    for _ in range(400):
        a = rnd.randrange(N + gi); b = rnd.randrange(N + gi); tt = rnd.choice([[0,1,1,0],[0,0,0,1],[0,1,1,1],[0,0,1,0],[0,1,0,0],[1,0,0,0],[1,1,1,0],[1,0,0,1],[1,1,0,1],[1,0,1,1],[0,0,1,1],[1,1,0,0],[0,1,0,1],[1,0,1,0]])
        x, y = T[a], T[b]
        r = ((~x & ~y) if tt[0] else 0) | ((~x & y) if tt[1] else 0) | ((x & ~y) if tt[2] else 0) | ((x & y) if tt[3] else 0)
        if isinstance(r, int): continue
        if (r == tgt).all() and [a, b] != C['gates'][gi][:2]:
            g['gates'][gi] = [a, b, tt]; return g
    return C

def prune(C):
    """drop dead gates"""
    N = C['n'] * C['w']; LV = live(C); m = {i: i for i in range(N)}
    gates = []
    for gi in LV:
        a, b, tt = C['gates'][gi]; m[N + gi] = N + len(gates); gates.append([m[a], m[b], tt])
    return dict(n=C['n'], w=C['w'], gates=gates, outputs=[m[o] for o in C['outputs']])

if __name__ == '__main__':
    n, w, start, seed, secs = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), float(sys.argv[5])
    pos = int(sys.argv[6]) if len(sys.argv) > 6 else None
    rnd = random.Random(seed); C = prune(circuits(n, w)[start]); T = tables(C)
    cur = score(evalC(C), pos); best = (cur, C); t0 = time.time(); it = 0; temp = 1.0
    while time.time() - t0 < secs:
        it += 1
        C2 = mutate(C, rnd, T)
        if C2 is C: continue
        C2 = prune(C2)
        if len(C2['gates']) > 3 * len(C['gates']) + 30: continue
        s = score(evalC(C2), pos)
        d = (s[0] - cur[0]) * 10 + (s[1] - cur[1]) * 0.01
        if d <= 0 or rnd.random() < 2.718 ** (-d / temp):
            C, cur, T = C2, s, tables(C2)
            if cur < best[0]: best = (cur, C); print(it, cur, len(C['gates']), flush=True)
    json.dump(best[1], open(f'b2pb_anneal_{n}_{w}_{start}_{seed}.json', 'w'))
    print('final', best[0], 'iters', it)
