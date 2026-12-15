"""For every stored 3-key family (w in {2,3}) and its dual: the six single-top-fixing kills; report the min over
families of max kill, and families with all six kills <= 3."""
import sys, os, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'cell33'))
import thinmask as tm, kf
best = []
for f in (sys.argv[1:] or tm.files()):
    c = tm.load(f); V = c['n'] * c['w']; ctx = tm.Ctx(V); cols = kf.evaluate(c)
    ok = kf.sort_ok(c, cols) if c.get('outputs') else False
    G = [np.array(t, np.uint8) for t in cols[V:]]
    for ver in ('c0', 'c1'):
        Gv = G if ver == 'c0' else [1 - g[::-1] for g in G]
        S = list({g.tobytes(): g for g in Gv}.values()); N0 = tm.Ncls(ctx, S)
        k = [N0 - tm.Ncls(ctx, tm.image(ctx, S, [(t * c['w'], b)])) for t in range(3) for b in (0, 1)]
        best.append((max(k), os.path.relpath(f, os.path.join(HERE, '..')), ver, ok, k))
best.sort()
for b in best[:15]: print(b)
for b in best:
    if b[3] and b[0] <= 3: print('SORTER<=3', b)
print('families with all six kills <= 3:', sum(1 for b in best if b[0] <= 3), 'of', len(best))
