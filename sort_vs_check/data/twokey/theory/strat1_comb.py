"""strat1_comb: abstract combinatorial core of the one-sided Lemma-O count.
Model: outputs i=1..n, thr_i(w)=[w>=i] (w = weight of the tops).  Side-1 AND-type output i is an edge (P,Q) with P&Q = thr_i pointwise, P,Q in U u {thr_j : j != i}
(U = non-X vertices, free Boolean profiles per weight; pointwise freedom, y-dependence ignored => LOWER bound on |U|).  Edge i may not join two X vertices (the gate would recompute an existing class).
Order condition: an X endpoint thr_j must be computed before o_i  (j earlier in canonical order; we allow any order, i.e. we take the minimum over orders by letting the order be free).
Question: smallest |U| = number of non-X vertices needed for n edges; solve by SAT-like exhaustive search for small n."""
import itertools, sys
def feasible(n, u, edges):
    # vertices: 0..u-1 are U, u..u+n-1 are thr_1..thr_n
    for w in range(n + 1):
        ok = False
        for bits in range(1 << u):
            val = [(bits >> k) & 1 for k in range(u)] + [1 if j + 1 <= w else 0 for j in range(n)]
            good = True
            for i, (a, b) in enumerate(edges):
                if (val[a] & val[b]) != (1 if i + 1 <= w else 0): good = False; break
            if good: ok = True; break
        if not ok: return False
    return True
def search(n, u):
    verts = list(range(u + n))
    choices = []
    for i in range(n):
        ch = []
        for a, b in itertools.combinations(verts, 2):
            if a >= u and b >= u: continue          # both X
            if a == u + i or b == u + i: continue   # o_i cannot be its own input
            ch.append((a, b))
        choices.append(ch)
    # prune by weight-by-weight is expensive; use DFS with partial feasibility
    def rec(i, edges):
        if i == n: return list(edges)
        for e in choices[i]:
            edges.append(e)
            if partial_ok(n, u, edges) :
                r = rec(i + 1, edges)
                if r: return r
            edges.pop()
        return None
    return rec(0, [])
def partial_ok(n, u, edges):
    for w in range(n + 1):
        ok = False
        for bits in range(1 << u):
            val = [(bits >> k) & 1 for k in range(u)] + [1 if j + 1 <= w else 0 for j in range(n)]
            if all((val[a] & val[b]) == (1 if i + 1 <= w else 0) for i, (a, b) in enumerate(edges)): ok = True; break
        if not ok: return False
    return True
if __name__ == '__main__':
    for n in range(1, 7):
        for u in range(1, 2 * n + 2):
            r = search(n, u)
            if r:
                print('n', n, 'min |U| =', u, 'edges (U=0..u-1, X=u..)', r, flush=True); break
