import sys, itertools, glob
from strat5_lib import *
for p in sorted(glob.glob(os.path.join(HERE, '..', '..', 'layermenu', 'bzfam', '*.json')) + glob.glob(os.path.join(HERE, '..', '..', 'blockzero', 'sorter_*.json'))):
    try: c = load_bz(p)
    except Exception as e: print(p, 'skip', e); continue
    if c['n'] * c['w'] > 12: print(os.path.basename(p), 'too big'); continue
    F = Fam(c)
    assert kf.sort_ok(c, F.cols)
    print(os.path.basename(p), 'n', F.n, 'w', F.w, 'N', F.N, '|RuX|', len(F.R | F.X))
    for cc in (0, 1):
        D = F.D(F.Z(cc)); row = []
        for P in itertools.combinations(range(F.n), 2):
            oth = [i for i in range(F.n) if i not in P]
            row.append((len(F.D(F.Z(cc, oth))), len(D) - len(F.D(F.Z(cc, oth)))))
        print('  c', cc, 'kill(Z)', len(D), '(others,pairstep) per pair', row)
