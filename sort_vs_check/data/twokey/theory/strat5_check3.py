"""Independent re-check on blockzero sorter_3_3_{1,2} (n=3 keys of 3 bits): ThinMaskedOpen3 instance?  Uses kf.loss only."""
import sys; from strat5_lib import *
import numpy as np
for nm in ('layermenu/bzfam/sorter_3_3_1.json', 'layermenu/bzfam/sorter_3_3_2.json'):
    c = load_bz(os.path.join(HERE, '..', '..', nm)); cols = kf.evaluate(c); assert kf.sort_ok(c, cols)
    n, w = c['n'], c['w']; tops = [i * w for i in range(n)]
    N0 = kf.loss(c, cols, {})[0]
    for i in range(n):
        a, b = [t for k, t in enumerate(tops) if k != i]
        _, N1 = kf.loss(c, cols, {tops[i]: 0}); _, N2 = kf.loss(c, cols, {tops[i]: 0, a: 0, b: 0})
        # K-set of S2: nontrivial classes of S2 that are functions of (a,b) alone
        sel = kf.restrict_mask(n, w, {tops[i]: 0}); X = kf.inputs(n, w)
        V = n * w; free = [v for v in range(V) if v != tops[i]]
        tr = kf.trivset([cols[v][sel] for v in free])
        S2 = {}
        for g in cols[V:]:
            r = g[sel]; nr = kf.norm(r)
            if nr in tr: continue
            S2[nr] = r
        # dependence on other free vars: r depends only on (a,b) iff constant on fibres
        fn_ab = 0
        xa = X[a][sel]; xb = X[b][sel]
        for nr, r in S2.items():
            ok = True
            for (p, q) in itertools.product((0, 1), repeat=2):
                m = (xa == p) & (xb == q); v = r[m]
                if v.min() != v.max(): ok = False; break
            fn_ab += ok
        print(nm, 'top', i, 'N', N0, '| N(S|top_i:=0)', N1, 'kill', N0 - N1, '| pair step N(S2)-N(S2|a=b=0) =', N1 - N2, '| classes of S2 that are functions of (a,b) alone:', fn_ab, '(|K|=3 means AND,OR + g)')
