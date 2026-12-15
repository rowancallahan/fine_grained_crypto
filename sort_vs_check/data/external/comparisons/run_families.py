"""Section 'Families': alive sets per family on all pool sorters; inclusion-exclusion (Bonferroni) bounds."""
import itertools, json, statistics, sys
from families import *
def bonf(S, g, ov):
    return sum(g[i] for i in S) - sum(ov[i][j] for i, j in itertools.combinations(S, 2))
out = []
for w in (2, 3):
    fams = family_list(w); names = [f[0] for f in fams]; m = len(fams)
    typ = ['fix' if x.startswith('fix') else 'D' if x.startswith('D') else 'near' for x in names]
    for name, g_, o in pool(3, w):
        A = alive_sets(3, w, g_, o, fams); sets = [A[n] for n in names]
        g = [len(s) for s in sets]; ov = [[len(sets[i] & sets[j]) for j in range(m)] for i in range(m)]
        best = {}
        for sz in (1, 2, 3, 4):
            bs = max(itertools.combinations(range(m), sz), key=lambda S: bonf(S, g, ov))
            best[sz] = (bonf(bs, g, ov), [names[i] for i in bs], len(set().union(*[sets[i] for i in bs])))
        # greedy
        S = []; cur = 0
        while True:
            c = max(((bonf(S + [i], g, ov), i) for i in range(m) if i not in S), default=None)
            if c is None or c[0] <= cur: break
            S.append(c[1]); cur = c[0]
        # type-wise stats
        def fr(t1, t2):
            v = [ov[i][j] / min(g[i], g[j]) for i in range(m) for j in range(i + 1, m) if typ[i] == t1 and typ[j] == t2 and min(g[i], g[j]) > 0]
            return round(statistics.mean(v), 3) if v else None
        out.append(dict(w=w, name=name, size=len(g_), nand=all(op == NAND for _, _, op in g_), target=8 * w - 4,
                        g_fix=[g[i] for i in range(m) if typ[i] == 'fix'], g_D=[g[i] for i in range(m) if typ[i] == 'D'], g_near=[g[i] for i in range(m) if typ[i] == 'near'],
                        union_all=len(set().union(*sets)), bonf_all=sum(g) - sum(ov[i][j] for i, j in itertools.combinations(range(m), 2)),
                        best=best, greedy=(cur, [names[i] for i in S]),
                        ovfrac=dict(fixfix=fr('fix', 'fix'), DD=fr('D', 'D'), fixD=fr('fix', 'D'), near=fr('near', 'near'), Dnear=fr('D', 'near'))))
json.dump(out, open('families.json', 'w'))
