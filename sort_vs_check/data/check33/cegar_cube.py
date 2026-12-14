#!/usr/bin/env python3
"""CEGAR cube: usage cegar_cube.py s chunk  (chunk in 0..179 fixes gate 0 = (input pair, op)). Incremental rows; same normal-form encoding as ../search/sat.py."""
import sys, itertools, random, time, json
from pysat.solvers import Cadical153
n, w, s = 3, 3, int(sys.argv[1]); seed = 0; chunk = int(sys.argv[2]); assert 0 <= chunk < 180
N = n*w; R = 1 << N; W = N + s
random.seed(seed)
def keys(x): return [sum(((x >> (i*w+j)) & 1) << (w-1-j) for j in range(w)) for i in range(n)]
T = [int(k == sorted(k)) for k in map(keys, range(R))]
assert T[0] == 1; Tn = [t ^ 1 for t in T]          # complement output so row 0 -> 0
cnt = itertools.count(1)
S = {(i,j,k): next(cnt) for i in range(N, W) for k in range(i) for j in range(k)}
F = {(i,p,q): next(cnt) for i in range(N, W) for (p,q) in ((0,1),(1,0),(1,1))}
G = {i: next(cnt) for i in range(W)}                # output wire selector (inputs only if they equal target: never)
sol = Cadical153()
def add(c): sol.add_clause(c)
add([G[i] for i in range(N, W)])
for i in range(N): add([-G[i]])
for a, b in itertools.combinations(range(N, W), 2): add([-G[a], -G[b]])
for i in range(N, W):
    sel = [S[i,j,k] for k in range(i) for j in range(k)]
    add(sel)
    for a, b in itertools.combinations(sel, 2): add([-a, -b])
    f01, f10, f11 = F[i,0,1], F[i,1,0], F[i,1,1]
    add([f01,f10,f11]); add([f01,-f10,-f11]); add([-f01,f10,-f11])
    use = [S[i2,j,k] for i2 in range(i+1, W) for k in range(i2) for j in range(k) if i in (j,k)] + [G[i]]
    add(use)
for i in range(N, W-1):                              # same symmetry breaking as sat.py
    for k in range(i):
        for j in range(k):
            for k2 in range(i):
                for j2 in range(k2):
                    if (k2,j2) < (k,j): add([-S[i,j,k], -S[i+1,j2,k2]])
            for fa in range(8):
                for fb in range(8):
                    if fa >= fb:
                        c0 = [-S[i,j,k], -S[i+1,j,k]]
                        for bit, pq in enumerate(((0,1),(1,0),(1,1))):
                            c0.append(-F[i,*pq] if (fa>>bit)&1 else F[i,*pq])
                            c0.append(-F[i+1,*pq] if (fb>>bit)&1 else F[i+1,*pq])
                        add(c0)
X = {}
def xl(i, r, val):
    if i < N: return [] if ((r >> i) & 1) == val else None
    return [-X[i,r]] if val else [X[i,r]]
pairs = [(j,k) for k in range(N) for j in range(k)]
codes = [(0,0,1),(0,1,0),(1,0,0),(1,1,0),(1,1,1)]
pj, pk = pairs[chunk // 5]; cd = codes[chunk % 5]
add([S[N,pj,pk]])
for q,v in zip(((0,1),(1,0),(1,1)), cd): add([F[N,*q] if v else -F[N,*q]])
rows = set()
def addrow(r):
    if r in rows or r == 0: return
    rows.add(r)
    for i in range(N, W): X[i,r] = next(cnt)
    for i in range(N, W): add([-G[i], X[i,r] if Tn[r] else -X[i,r]])
    for i in range(N, W):
        for k in range(i):
            for j in range(k):
                sv = S[i,j,k]
                for a in (0,1):
                    for b in (0,1):
                        for c in (0,1):
                            lj = xl(j, r, b); lk = xl(k, r, c)
                            if lj is None or lk is None: continue
                            c0 = [-sv] + xl(i, r, a) + lj + lk
                            if (b,c) == (0,0):
                                if a == 0: continue
                                add(c0)
                            else: add(c0 + [-F[i,b,c] if a == 0 else F[i,b,c]])
def evalc(m, r):
    v = [(r >> p) & 1 for p in range(N)]
    for i in range(N, W):
        (j,k), = [(j,k) for k in range(i) for j in range(k) if S[i,j,k] in m]
        tt = {(0,1): F[i,0,1] in m, (1,0): F[i,1,0] in m, (1,1): F[i,1,1] in m, (0,0): False}
        v.append(int(tt[(v[j], v[k])]))
    (o,), = [(i,) for i in range(N, W) if G[i] in m]
    return v[o]
for r in random.sample(range(R), 40): addrow(r)
t0 = time.time(); it = 0
while True:
    it += 1
    if not sol.solve(): print('UNSAT', s, 'rows', len(rows), round(time.time()-t0), flush=True); print('DONE', s, chunk, 'UNSAT', flush=True); sys.exit()
    m = set(l for l in sol.get_model() if l > 0)
    bad = [r for r in range(R) if evalc(m, r) != Tn[r]]
    if not bad:
        gates = []
        for i in range(N, W):
            (j,k), = [(j,k) for k in range(i) for j in range(k) if S[i,j,k] in m]
            gates.append([j,k,[0,int(F[i,0,1] in m),int(F[i,1,0] in m),int(F[i,1,1] in m)]])
        print('SAT', s, json.dumps(gates), 'out', [i for i in range(N,W) if G[i] in m], '(output complemented)', flush=True); print('DONE', s, chunk, 'SAT', flush=True); sys.exit()
    for r in random.sample(bad, min(len(bad), 8)): addrow(r)
    if it % 20 == 0: print('it', it, 'rows', len(rows), round(time.time()-t0), flush=True)
