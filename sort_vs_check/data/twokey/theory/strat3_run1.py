import sys, itertools
from strat3_lib import *
fams = fam_circuits()
for nm, c in fams.items():
    if c['n'] * c['w'] > 12: continue
    try: F = Fam(c)
    except AssertionError as e: print(nm, 'skip', e); continue
    n, w = F.n, F.w
    N = F.N(F.G, [])
    print(f'== {nm} n={n} w={w} N={N} 2n={2*n}')
    res = {}
    for order in itertools.permutations(range(w), w - 1):
        for cs in itertools.product((0, 1), repeat=w - 1):
            pr = peel_profile(F, list(zip(order, cs)))
            res[(order, cs)] = pr
    tot = lambda pr: sum(p['kill'] for p in pr)
    best = max(res, key=lambda k: tot(res[k])); worst = min(res, key=lambda k: tot(res[k]))
    print('  worst total', tot(res[worst]), worst, [(p['kill'], p['RC']) for p in res[worst]], ' best', tot(res[best]), best, '  2n(w-1)=', 2 * n * (w - 1))
    for k in [(tuple(range(w - 1)), (0,) * (w - 1)), (tuple(range(w - 1)), (1,) * (w - 1))]:
        print('  topdown c=', k[1], [(p['kill'], p['RC'], p['merge'], p['lit']) for p in res[k]])
    # first-layer-only (parallel) table
    print('  single Z(j,c) on F: ', {(j, cc): peel_profile(F, [(j, cc)])[0]['kill'] for j in range(w) for cc in (0, 1)})
