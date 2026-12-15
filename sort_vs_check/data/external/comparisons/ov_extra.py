"""Overlap distribution among families; D-vs-D pairs with different (p,q) and different pair/third roles."""
import itertools, statistics
from families import *
for w in (2, 3):
    fams = family_list(w); names = [f[0] for f in fams]; m = len(fams)
    for kind in ('B2', 'NAND'):
        fr = []; fD = []; low = 0; tot = 0; minfr = 1
        for name, g_, o in pool(3, w):
            if all(op == NAND for _, _, op in g_) != (kind == 'NAND'): continue
            A = alive_sets(3, w, g_, o, fams); S = [A[n] for n in names]
            for i, j in itertools.combinations(range(m), 2):
                mg = min(len(S[i]), len(S[j]))
                if mg == 0: continue
                f = len(S[i] & S[j]) / mg; fr.append(f); tot += 1; low += f < 0.5; minfr = min(minfr, f)
                if names[i].startswith('D') and names[j].startswith('D'): fD.append(f)
        print(f'w={w} {kind}: pairs {tot}, mean overlap/min(g) {statistics.mean(fr):.2f}, min {minfr:.2f}, share<0.5: {low/tot:.2f}; D-D mean {statistics.mean(fD):.2f} min {min(fD):.2f}')
