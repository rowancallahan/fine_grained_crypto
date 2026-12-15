"""Survey of all stored 3-key sorter circuits (w in {2,3}): N(S), gate count, max single-top kill over (i,c).
Kill is monotone under adding gates (see H3CHECK.md), so only minimal circuits matter for the S hypothesis."""
import os, sys, glob
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'keyfix'))
import numpy as np, thinmask as tm, kf
rows = []
for f in tm.files():
    c = tm.load(f)
    try:
        cols = kf.evaluate(c); ok = kf.sort_ok(c, cols)
    except Exception: continue
    if not ok: continue
    V = c['n'] * c['w']; ctx = tm.Ctx(V)
    G = list({np.array(t, np.uint8).tobytes(): np.array(t, np.uint8) for t in cols[V:]}.values())
    N0 = tm.Ncls(ctx, G)
    ks = sorted(N0 - tm.Ncls(ctx, tm.image(ctx, G, [(i * c['w'], cc)])) for i in range(3) for cc in (0, 1))
    rows.append((c['w'], N0, len(c['gates']), ks, os.path.relpath(f, os.path.join(HERE, '..'))))
rows.sort()
for w in (2, 3):
    R = [r for r in rows if r[0] == w]
    print(f'w={w}: {len(R)} stored sorters; smallest N={min(r[1] for r in R)}; min over circuits of max single-top kill = {min(r[3][-1] for r in R)}; min over circuits of min kill = {min(r[3][0] for r in R)}')
    for r in sorted(R, key=lambda r: (r[3][-1], r[1]))[:5]: print('   best', r)
