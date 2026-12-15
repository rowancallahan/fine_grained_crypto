"""rankc_stored: on stored sorter circuits, per layer j: Q_j(S) = rank of 2nd-derivative tests meeting layer j on all gate classes (ANF monomials |m|>=2 meeting layer j),
Q_j(O) same on outputs, rlD_j(max over c) exact restriction loss.  Tests: is rlD_j <= Q_j(S)-? and interior gain Q_j(S)-Q_j(O) vs 3n-5."""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np, phi_lib as P, phi_run
from rankc_second import anf, rank, toint
from collections import defaultdict
agg = defaultdict(list)
for nm, d in phi_run.fams():
    try:
        c = P.norm_circ(d) if not isinstance(d['gates'][0][2], tuple) else d
        if not P.sort_ok(c): continue
    except Exception: continue
    n, w = c['n'], c['w']; V = n*w
    if V > 12: continue
    cols, m, _ = P.evaluate(c); idx = np.arange(1 << V)
    pc = np.array([bin(x).count('1') for x in range(1 << V)], dtype=np.int8); high = pc >= 2
    A = [anf(cols[g].copy(), V) for g in range(V, len(cols))]; O = [anf(cols[o].copy(), V) for o in c['outputs']]
    dimU = P.span_dim(cols, m)
    for j in range(w):
        mask = 0
        for i in range(n): mask |= 1 << (V-1-(i*w+j))
        meet = (idx & mask) != 0
        QS = rank([toint(a*(high & meet)) for a in A]); QO = rank([toint(a*(high & meet)) for a in O])
        rl = max(dimU - P.span_dim(P.evaluate(c, {v: cc for v in P.layer(c, j)})[0], V-n) - n for cc in (0, 1))
        agg[(n, w)].append((nm, j, QS, QO, rl))
for (n, w), L in sorted(agg.items()):
    gain = [q-o for _, _, q, o, _ in L]; viol = [x for x in L if x[4] > x[2]]
    print(f"n={n} w={w} circuits*layers={len(L)} 3n-5={3*n-5} Q_O range {min(x[3] for x in L)}-{max(x[3] for x in L)} gain min/max {min(gain)}/{max(gain)}  rl>Q_S violations {len(viol)}; rl-QO min {min(x[4]-x[3] for x in L)}")
    best = defaultdict(int)
    for nm, j, q, o, rl in L: best[nm] = max(best[nm], rl)
    print("   min over circuits of max-layer rl:", min(best.values()), " | min gain at layer with rl=max:", min(q-o for nm, j, q, o, rl in L if rl == best[nm]))
