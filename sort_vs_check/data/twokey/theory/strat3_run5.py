"""Is the sequential kill of Z(j2,c2) on F|Z(j1,c1) at least the parallel kill of Z(j2,c2) on F?  (needed to charge sequential to parallel layer data)"""
import itertools
from strat3_lib import *
fams = fam_circuits(); tot = 0; viol = []
for nm, c in fams.items():
    if c['n'] * c['w'] > 12 or c['w'] < 3: continue
    try: F = Fam(c)
    except AssertionError: continue
    par = {(j, cc): peel_profile(F, [(j, cc)])[0]['kill'] for j in range(F.w) for cc in (0, 1)}
    for (j1, c1), (j2, c2) in itertools.product(par, par):
        if j1 == j2: continue
        s = peel_profile(F, [(j1, c1), (j2, c2)])[1]['kill']; tot += 1
        if s < par[(j2, c2)]: viol.append((nm, (j1, c1), (j2, c2), s, par[(j2, c2)]))
print('pairs', tot, 'seq<par:', len(viol)); print(viol[:12])
