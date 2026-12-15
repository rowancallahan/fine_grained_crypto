"""Local search minimising max_{2n extreme fixings} kill'_dce over SL circuits that still contain the sorter.
usage: ls_sem.py start.json secs seed out.json [maxN]   (start: keyfix format [op,a,b])"""
import sys, json, random, time, math
from advsem import *
path, secs, seed, out = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
maxN = int(sys.argv[5]) if len(sys.argv) > 5 else 10**9
n, w, gates, _ = load_kf(path); E = setup(n, w); V = E['V']; FULL = E['FULL']
random.seed(seed)
c0 = cls_fn(E, FULL); triv = {0} | {c0(x) for x in E['var']}
WANT = {c0(x) for x in E['want']} - triv
OPS = [o for o in __import__('itertools').product((0, 1), repeat=4) if sum(o) not in (0, 4)]
def cost(g):
    W = wires(E, g)
    if not WANT <= {c0(t) for t in W[V:]}: return None
    N = Nclasses(E, W)
    if N > maxN: return None
    ks = []
    for key in E['fix']:
        r = fixing(E, g, W, key)
        if r is None: return None
        ks.append(N - r[0])
    return (max(ks), sum(ks), N), ks
def mutate(g):
    g = list(g); r = random.random(); L = len(g)
    if r < 0.25:   # insert
        p = random.randint(0, L); lim = V+p
        g.insert(p, (random.randrange(lim), random.randrange(lim), random.choice(OPS)))
        # shift refs >= V+p in later gates
        for t in range(p+1, L+1):
            a, b, o = g[t]; g[t] = (a+1 if a >= V+p else a, b+1 if b >= V+p else b, o)
    elif r < 0.45:   # delete (rewire consumers to random earlier wire)
        if L == 0: return g
        p = random.randrange(L); rep = random.randrange(V+p)
        del g[p]
        for t in range(p, L-1):
            a, b, o = g[t]
            a = rep if a == V+p else (a-1 if a > V+p else a); b = rep if b == V+p else (b-1 if b > V+p else b)
            g[t] = (a, b, o)
    elif r < 0.6:   # op change
        t = random.randrange(L); a, b, o = g[t]; g[t] = (a, b, random.choice(OPS))
    else:           # rewire one input
        t = random.randrange(L); a, b, o = g[t]
        if random.random() < .5: a = random.randrange(V+t)
        else: b = random.randrange(V+t)
        g[t] = (a, b, o)
    return g
cur = gates; cc = cost(cur); assert cc, 'start not sorter'
best = (cc[0], cur); t0 = time.time(); it = 0; T = 1.0
print('start', cc[0], cc[1], flush=True)
while time.time()-t0 < secs:
    it += 1
    g = mutate(cur)
    if random.random() < .3: g = mutate(g)
    c = cost(g)
    if c is None: continue
    d = (c[0][0]-cc[0][0])*3 + (c[0][1]-cc[0][1])/ (2*n) * 0.5 + (c[0][2]-cc[0][2])*0.02
    if d <= 0 or random.random() < math.exp(-d/T):
        cur, cc = g, c
        if cc[0] < best[0]:
            best = (cc[0], cur); print('best', cc[0], cc[1], it, round(time.time()-t0), flush=True)
    T = max(0.05, 1.0*(1-(time.time()-t0)/secs))
(m, s, N), g = best
json.dump(dict(n=n, w=w, gates=[[list(o), a, b] for a, b, o in g], outputs=[], note='kdce max=%d N=%d' % (m, N)), open(out, 'w'))
print('FINAL maxkdce', m, 'sum', s, 'N', N, 'iters', it)
