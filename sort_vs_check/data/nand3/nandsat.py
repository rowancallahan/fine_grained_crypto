# Exact NAND-only circuit search. usage: nandsat.py sort|check n w G
import sys
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc
kind, n, w, G = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
N = n*w; R = 1 << N
def keys(r): return [sum(((r >> (i*w+j)) & 1) << (w-1-j) for j in range(w)) for i in range(n)]
def targets(r):
    ks = keys(r)
    if kind == 'check': return [int(ks == sorted(ks))]
    s = sorted(ks); return [(s[i] >> (w-1-j)) & 1 for i in range(n) for j in range(w)]
NO = len(targets(0))
pool = IDPool(); V = lambda *a: pool.id(a); cl = []
val = lambda r, k: V('v', r, k)
for r in range(R):
    for i in range(N): cl.append([val(r,i)] if (r>>i)&1 else [-val(r,i)])
for g in range(G):
    k = N + g; pairs = [(a,b) for a in range(k) for b in range(a,k)]   # a==b allowed: inverter
    sel = [V('s',k,a,b) for a,b in pairs]; cl.append(sel); cl.extend(CardEnc.atmost(sel,1,vpool=pool).clauses)
    for (a,b),s in zip(pairs,sel):
        for r in range(R):
            # v_k = NAND(v_a, v_b)
            cl += [[-s, val(r,a), val(r,k)], [-s, val(r,b), val(r,k)], [-s, -val(r,a), -val(r,b), -val(r,k)]]
    # symmetry: every gate except last-used must be used later or be an output: skip
for o in range(NO):
    sel = [V('o',o,k) for k in range(N+G)]; cl.append(sel)
    for k in range(N+G):
        for r in range(R):
            t = targets(r)[o]; cl.append([-V('o',o,k), val(r,k) if t else -val(r,k)])
s = Cadical153(bootstrap_with=cl); res = s.solve()
print(kind, n, w, G, 'SAT' if res else 'UNSAT', flush=True)
if res:
    m = set(x for x in s.get_model() if x > 0)
    gl = []
    for g in range(G):
        k = N+g
        for a in range(k):
            for b in range(a,k):
                if V('s',k,a,b) in m: gl.append((a,b))
    print(' gates', gl); print(' outs', [next(k for k in range(N+G) if V('o',o,k) in m) for o in range(NO)])
