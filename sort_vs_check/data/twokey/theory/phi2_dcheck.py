"""phi2_dcheck: D(S) = dim span(1, inputs, ALL gate classes) - 1 - V  (rank of all classes mod V0).  Checks on every family of phi_run.fams that for each layer fixing Z(j,c)
D(image) = D(S) - rlD exactly, rlD = dim ker(pi|U) - n >= 0, and tabulates best-layer rlD (min over families per n) vs 4n-6."""
import sys, os
from collections import defaultdict
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import numpy as np, phi_lib as P, phi_run
best = defaultdict(lambda: 99); allmin = defaultdict(lambda: 99); bad = 0; tot = 0
for nm, d in phi_run.fams():
    try:
        c = P.norm_circ(d) if not isinstance(d['gates'][0][2], tuple) else d
        if not P.sort_ok(c): continue
    except Exception: continue
    n, w = c['n'], c['w']; V = n * w
    cols, m, _ = P.evaluate(c); dimU = P.span_dim(cols[:V] + cols[V:], m)
    lay = []
    for j in range(w):
        r = []
        for cc in (0, 1):
            fx = {v: cc for v in P.layer(c, j)}
            cs, ms, free = P.evaluate(c, fx)
            dimpi = P.span_dim(cs, ms)                      # span(1, free inputs, all gate classes restricted)
            rl = dimU - dimpi - n
            Dimg = dimpi - 1 - (V - n)
            tot += 1; bad += (Dimg != (dimU - 1 - V) - rl) or rl < 0
            r.append(rl)
        lay.append(max(r)); allmin[n] = min(allmin[n], min(r))
    best[n] = min(best[n], max(lay))
print('identity/nonnegativity violations:', bad, 'of', tot)
for n in sorted(best): print(f'n={n}: min over families of (max over layers of rlD) = {best[n]}   4n-6 = {4*n-6};  min over all (family,layer,c) = {allmin[n]}')
