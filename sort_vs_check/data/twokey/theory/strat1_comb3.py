"""strat1_comb3: pointwise model with the three output-gate kinds (meet = AND-type active at side 1: P&Q = t_i; join = OR/AND-type active at side 0: P|Q = t_i; xor: P^Q = t_i^eps).
All n outputs i=1..n are realised.  Vertices: U (free, non-X) u of them, X = thr_1..thr_n.  Cost = |U_1| + |U_0| where U_1 = non-X endpoints of meet and xor edges (they die on side 1 and are not in R u X),
U_0 = non-X endpoints of join and xor edges.  Order: o_i may use thr_j only if j is before i in the canonical order = label order is NOT assumed: we enumerate a permutation sigma of the outputs
(the canonical order); X endpoint thr_j allowed iff sigma-position(j) < sigma-position(i).  Pure pointwise model (y-dependence ignored): gives a valid LOWER bound on the true cost.
Prints min cost over all structures for n=2,3 (u up to a cap)."""
import itertools, sys
def feas_w(n, u, edges, w):
    for bits in range(1 << u):
        val = [(bits >> k) & 1 for k in range(u)] + [1 if j + 1 <= w else 0 for j in range(n)]
        good = True
        for (i, ty, eps, a, b) in edges:
            t = 1 if i <= w else 0
            if ty == 'm': r = val[a] & val[b]
            elif ty == 'j': r = val[a] | val[b]
            else: r = val[a] ^ val[b] ^ eps
            if r != t: good = False; break
        if good: return True
    return False
def feas(n, u, edges): return all(feas_w(n, u, edges, w) for w in range(n + 1))
def best(n, umax):
    bestc = None; bestS = None
    for perm in itertools.permutations(range(1, n + 1)):
        pos = {l: k for k, l in enumerate(perm)}
        for u in range(1, umax + 1):
            verts = list(range(u + n))
            def choices(i):
                out = []
                for ty, eps in (('m', 0), ('j', 0), ('x', 0), ('x', 1)):
                    for a, b in itertools.combinations(verts, 2):
                        ok = True
                        for v in (a, b):
                            if v >= u:
                                j = v - u + 1
                                if j == i or pos[j] > pos[i]: ok = False
                        if a >= u and b >= u: ok = False
                        if ok: out.append((i, ty, eps, a, b))
                return out
            ch = {i: choices(i) for i in range(1, n + 1)}
            sol = []
            def rec(k, edges):
                nonlocal bestc, bestS
                if k == n:
                    U1 = set(); U0 = set()
                    for (i, ty, eps, a, b) in edges:
                        for v in (a, b):
                            if v < u:
                                if ty in ('m', 'x'): U1.add(v)
                                if ty in ('j', 'x'): U0.add(v)
                    c = len(U1) + len(U0)
                    if bestc is None or c < bestc: bestc = c; bestS = (perm, list(edges), u)
                    return
                i = perm[k]
                for e in ch[i]:
                    edges.append(e)
                    if feas(n, u, edges): rec(k + 1, edges)
                    edges.pop()
            rec(0, [])
    return bestc, bestS
if __name__ == '__main__':
    n = int(sys.argv[1]); umax = int(sys.argv[2])
    c, S = best(n, umax); print('n', n, 'min cost |U_1|+|U_0| =', c); print(S)
