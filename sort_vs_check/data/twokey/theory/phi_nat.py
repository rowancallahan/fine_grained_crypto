"""phi_nat: gate-role census of the natural comparator-network circuits: which gates carry rank (non-output AND/OR-type classes) vs XOR-type (rank 0 when their inputs are in U_no)
and how many are output classes.  Phi = nw + rank_no; per comparator-layer the xor-style circuit has 1 shared XOR t, 3 compare gates (u=a^gt, v=u&t, gt'=v^gt), 3 move (p=gt&t, min=a^p, max=b^p)."""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import phi_lib as P, phi_run, numpy as np
fl = dict(phi_run.fams(12))
print('name  N  classes: and-type(non-out) xor-type(non-out) outputs | rank_no  Phi | #comparators C | n+2C per layer  vs 5n-6')
C = {2: 1, 3: 3, 4: 5}
for nm in sorted(fl):
    if not nm.startswith('nat_'): continue
    c = P.norm_circ(fl[nm]); n, w = c['n'], c['w']; V = n * w; b = P.phi_full(c); cols = b['_cols']
    outc = {P.nkey(cols[o]) for o in c['outputs']}
    tri = {P.nkey(np.zeros_like(cols[0]))} | {P.nkey(cols[v]) for v in range(V)}
    seen = set(); na = nx = 0
    for gi, (a, bb, op) in enumerate(c['gates']):
        k = P.nkey(cols[V + gi])
        if k in tri or k in outc or k in seen: continue
        seen.add(k)
        if sum(op) in (1, 3): na += 1
        else: nx += 1
    print(f"{nm:16s} N={b['N']:3d} and={na:3d} xor={nx:3d} out={b['nout']:2d} | rank_no={b['rank_no']:3d} Phi={b['Phi']:3d} | C={C[n]} per-layer n+2C={n+2*C[n]} (5n-6={5*n-6}) Phi/w={b['Phi']/w:.2f}")
