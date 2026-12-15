"""strat1_comb2: same pointwise model as strat1_comb, but only a SUBSET S of the n output labels is realised by meet edges (the other thr_j stay available as free X vertices).
Reports min |U| (non-X vertices) vs |S|; prediction of the 'new endpoint per edge' lemma: |U| >= |S|+1."""
import itertools, sys
from strat1_comb import partial_ok
def search(n, u, S):
    verts = list(range(u + n)); labels = sorted(S)
    choices = []
    for i in labels:
        ch = []
        for a, b in itertools.combinations(verts, 2):
            if a >= u and b >= u: continue
            if a == u + i - 1 or b == u + i - 1: continue
            ch.append((a, b))
        choices.append(ch)
    def ok(edges):
        for w in range(n + 1):
            good = False
            for bits in range(1 << u):
                val = [(bits >> k) & 1 for k in range(u)] + [1 if j + 1 <= w else 0 for j in range(n)]
                if all((val[a] & val[b]) == (1 if labels[k] <= w else 0) for k, (a, b) in enumerate(edges)): good = True; break
            if not good: return False
        return True
    def rec(k, edges):
        if k == len(labels): return list(edges)
        for e in choices[k]:
            edges.append(e)
            if ok(edges):
                r = rec(k + 1, edges)
                if r: return r
            edges.pop()
        return None
    return rec(0, [])
if __name__ == '__main__':
    n = int(sys.argv[1]); bad = 0
    for m in range(1, n + 1):
        for S in itertools.combinations(range(1, n + 1), m):
            for u in range(1, m + 3):
                if search(n, u, S):
                    flag = '' if u >= m + 1 else '   <-- VIOLATES |U|>=|S|+1'
                    if flag: bad += 1
                    print('n', n, 'S', S, 'min|U|', u, flag, flush=True); break
    print('violations', bad)
