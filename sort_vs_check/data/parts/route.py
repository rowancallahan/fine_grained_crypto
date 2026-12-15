# ROUTE(n,w): min B2 gates to output the sorted keys when comparison bits are given as free extra inputs.
# usage: route.py n w G mode   mode: all (c_ij=[k_i<=k_j], i<j) | adj (c_i=[k_i<=k_{i+1}]) | none
import sys, itertools
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc
n, w, G, mode = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
N = n*w; R = 1 << N
def keys(x): return [sum(((x >> (i*w+j)) & 1) << (w-1-j) for j in range(w)) for i in range(n)]
def extra(ks):
    if mode == 'all': return [int(ks[i] <= ks[j]) for i in range(n) for j in range(i+1, n)]
    if mode == 'adj': return [int(ks[i] <= ks[i+1]) for i in range(n-1)]
    return []
def outs(ks):
    s = sorted(ks); return [(s[i] >> (w-1-j)) & 1 for i in range(n) for j in range(w)]
NE = len(extra(keys(0))); nin = N + NE
pool = IDPool(); V = lambda *a: pool.id(a); cl = []
val = lambda r, k: V('v', r, k)
rows = []
for x in range(R):
    ks = keys(x); ins = [(x >> p) & 1 for p in range(N)] + extra(ks); rows.append((ins, outs(ks)))
for r, (ins, _) in enumerate(rows):
    for k, b in enumerate(ins): cl.append([val(r, k)] if b else [-val(r, k)])
for g in range(G):
    k = nin + g; pairs = [(a, b) for a in range(k) for b in range(a+1, k)]
    sel = [V('s', k, a, b) for a, b in pairs]; cl.append(sel); cl.extend(CardEnc.atmost(sel, 1, vpool=pool).clauses)
    for (a, b), s in zip(pairs, sel):
        for r in range(R):
            for va in (0, 1):
                for vb in (0, 1):
                    o = V('op', k, va, vb); lits = [-s, val(r,a) if va == 0 else -val(r,a), val(r,b) if vb == 0 else -val(r,b)]
                    cl += [lits + [-o, val(r, k)], lits + [o, -val(r, k)]]
# outputs: each output equals some node (input or gate), exactly
for o in range(N):
    sel = [V('o', o, k) for k in range(nin + G)]; cl.append(sel)
    for k in range(nin + G):
        for r, (_, tg) in enumerate(rows):
            cl.append([-V('o', o, k), val(r, k) if tg[o] else -val(r, k)])
s = Cadical153(bootstrap_with=cl); res = s.solve()
print(n, w, mode, G, 'SAT' if res else 'UNSAT', flush=True)
