import sys, itertools
from strat5_lib import *
from strat5_pairs import min_hit
base = os.path.join(HERE, '..', '..', 'blockzero', 'sorter_4_3_1.json')
c = load_bz(base); F = Fam(c); print('sorter ok', kf.sort_ok(c, F.cols), 'N', F.N, 'n,w', F.n, F.w)
for cc in (0, 1):
    D = F.D(F.Z(cc)); RX = F.R | F.X; E = D - RX
    print(f'c={cc} kill(Z)={len(D)} |R|={len(F.R)} |X|={len(F.X)} |RuX|={len(RX)} |E|={len(E)}')
    Fs = []
    for P in itertools.combinations(range(F.n), 2):
        oth = [i for i in range(F.n) if i not in P]
        D1 = F.D(F.Z(cc, oth)); D2 = D - D1; Fs.append(E - D1)
        print('  pair', P, 'kill(others)=', len(D1), 'pair step kill=', len(D2), '|F_P|=', len(E - D1))
    print('  hit', min_hit(Fs))
    # single-top steps
    for i in range(F.n):
        print('  single top', i, 'kill', len(F.D({F.tops[i]: cc})), '|R_i| readers of top', len({r for r in F.R if F.tops[i] in F.gate[r][1:]}))
