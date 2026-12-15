"""strat1_comb4: decision version of strat1_comb3 with cost pruning: is there a pointwise-model structure for n outputs with |U_1|+|U_0| <= B ?
usage: strat1_comb4.py n B part nparts   (perms split by index mod nparts).  Prints FOUND/NONE for its part."""
import itertools, sys
from strat1_comb3 import feas
def run(n, B, part, nparts):
    found = None; cnt = 0
    for pi, perm in enumerate(itertools.permutations(range(1, n + 1))):
        if pi % nparts != part: continue
        pos = {l: k for k, l in enumerate(perm)}
        for u in range(1, B + 1):
            verts = list(range(u + n))
            def choices(i):
                out = []
                for ty, eps in (('m', 0), ('j', 0), ('x', 0), ('x', 1)):
                    for a, b in itertools.combinations(verts, 2):
                        ok = a < u or b < u
                        for v in (a, b):
                            if v >= u:
                                j = v - u + 1
                                if j == i or pos[j] > pos[i]: ok = False
                        if ok: out.append((i, ty, eps, a, b))
                return out
            ch = {i: choices(i) for i in range(1, n + 1)}
            def cost(edges):
                U1 = set(); U0 = set()
                for (i, ty, eps, a, b) in edges:
                    for v in (a, b):
                        if v < u:
                            if ty in ('m', 'x'): U1.add(v)
                            if ty in ('j', 'x'): U0.add(v)
                return len(U1) + len(U0)
            def rec(k, edges):
                if k == n: return list(edges)
                i = perm[k]
                for e in ch[i]:
                    edges.append(e)
                    if cost(edges) <= B and feas(n, u, edges):
                        r = rec(k + 1, edges)
                        if r: return r
                    edges.pop()
                return None
            r = rec(0, [])
            if r: return (perm, u, r)
    return None
if __name__ == '__main__':
    n, B, part, nparts = map(int, sys.argv[1:5])
    print('n', n, 'B', B, 'part', part, '/', nparts, run(n, B, part, nparts), flush=True)
