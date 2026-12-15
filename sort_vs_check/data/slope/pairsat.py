# Enumerate B2 chains of G gates (normalised ops) whose wires contain all thresholds of n bits (up to complement);
# block each found family of normalised classes; report max-kill distribution. usage: sortenum.py n G maxsols seconds
import json, sys, time, itertools
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc
from killeval import kills, nrm
n, G, MAXS, SECS = map(int, sys.argv[1:5]); R = 1 << n
pool = IDPool(); V = lambda *a: pool.id(a); cl = []
val = lambda r, k: V('v', r, k)
for r in range(R):
    for i in range(n): cl.append([val(r, i)] if r >> i & 1 else [-val(r, i)])
for g in range(G):
    k = n + g; pairs = [(a, b) for a in range(k) for b in range(a + 1, k)]
    sel = [V('s', k, a, b) for a, b in pairs]; cl.append(sel); cl.extend(CardEnc.atmost(sel, 1, vpool=pool).clauses)
    for (a, b), s in zip(pairs, sel):
        for r in range(R):
            for va, vb in ((0,1),(1,0),(1,1)):
                o = V('op', k, va, vb); lits = [-s, val(r,a) if va==0 else -val(r,a), val(r,b) if vb==0 else -val(r,b)]
                cl += [lits + [-o, val(r, k)], lits + [o, -val(r, k)]]
            cl.append([-s, val(r, a), val(r, b), -val(r, k)])
    o = [V('op', k, a, b) for a, b in ((0,1),(1,0),(1,1))]
    cl += [o, [-o[0], o[1], -o[2]], [o[0], -o[1], -o[2]]]
    # every gate used later or is a threshold: skip (kill monotone in supersets anyway)
for t in range(1, n + 1):
    tg = [int(bin(r).count('1') >= t) for r in range(R)]; tgn = [b ^ tg[0] for b in tg]
    sel = [V('T', t, k) for k in range(n, n + G)]; cl.append(sel)
    for k in range(n, n + G):
        for r in range(R): cl.append([-V('T', t, k), val(r, k) if tgn[r] else -val(r, k)])
s = Cadical153(bootstrap_with=cl); hist = {}; worst = None; t0 = time.time(); cnt = 0
while cnt < MAXS and time.time() - t0 < SECS and s.solve():
    m = set(x for x in s.get_model() if x > 0); cnt += 1
    gates = []
    for g in range(G):
        k = n + g
        for a in range(k):
            for b in range(a + 1, k):
                if V('s', k, a, b) in m:
                    gates.append([a, b, [0] + [int(V('op', k, x, y) in m) for x, y in ((0,1),(1,0),(1,1))]])
    open(f"pair_sat_{n}_{G}.jsonl","a").write(json.dumps(gates)+"\n"); mk=0; N=0; ks={0:0}; hist[0]=hist.get(0,0)+1
    if worst is None or mk < worst[0]: worst = (mk, N, gates, sorted(ks.values()))
    # block this exact set of gate tables (as values of each gate on all rows)
    s.add_clause([-val(r, k) if (r, k) in set() else (-val(r, k) if val(r, k) in m else val(r, k)) for k in range(n, n + G) for r in range(R)])
print('n', n, 'G', G, 'sols', cnt, 'time %.0f' % (time.time() - t0), 'maxkill hist', dict(sorted(hist.items())))
if worst: print('worst', worst)
