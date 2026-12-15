"""D(p,q)-only inclusion-exclusion: max single alive set, best Bonferroni of subsets of size 2..4 (D families only), vs 8w-4."""
import itertools, statistics
from families import *
def bonf(S, g, ov): return sum(g[i] for i in S) - sum(ov[i][j] for i, j in itertools.combinations(S, 2))
for w in (2, 3):
    fams = [f for f in family_list(w) if f[0].startswith('D')]; names = [f[0] for f in fams]; m = len(fams); T = 8 * w - 4
    for kind in ('B2', 'NAND'):
        res = {1: [], 2: [], 3: [], 4: []}; ovf = []
        for name, g_, o in pool(3, w):
            if all(op == NAND for _, _, op in g_) != (kind == 'NAND'): continue
            A = alive_sets(3, w, g_, o, fams); S = [A[n] for n in names]; g = [len(s) for s in S]
            ov = [[len(S[i] & S[j]) for j in range(m)] for i in range(m)]
            for sz in res: res[sz].append(max(bonf(c, g, ov) for c in itertools.combinations(range(m), sz)))
        print(f'w={w} {kind} ({len(res[1])} circuits), target 8w-4={T}: best D-only Bonferroni by subset size: ' +
              ', '.join(f'{sz}: min {min(v)} med {statistics.median(v)} max {max(v)} (#>target {sum(x > T for x in v)})' for sz, v in res.items()))
