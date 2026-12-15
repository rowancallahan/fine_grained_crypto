"""Exact B2 synthesis with don't-cares (SAT, cadical via pysat).  A problem = (names, rows, targets):
rows = list of input vectors (tuples of 0/1, one per input wire); targets = list of tuples (one per output) of 0/1 per row.
Only the listed rows constrain the circuit (other input points are don't-care).  Gate = any non-degenerate 2-input function.
Output h must equal some gate wire or an input wire exactly (a complemented input costs a gate).  Min size = least s with SAT.
usage as library: solve(rows, targets, s) -> None (UNSAT) or gate list [(j,k,(f00,f01,f10,f11))] and out wires."""
import itertools, sys, time, json
from pysat.solvers import Solver
BAD = [(0,0,0,0),(1,1,1,1),(0,0,1,1),(1,1,0,0),(0,1,0,1),(1,0,1,0)]  # const, proj/neg of first/second arg (index 2p+q)
def solve(rows, targets, s, solver='cadical153'):
    R = len(rows); N = len(rows[0]); W = N + s
    cnt = itertools.count(1)
    X = {(i, r): next(cnt) for i in range(N, W) for r in range(R)}
    S = {(j, k, i): next(cnt) for i in range(N, W) for k in range(i) for j in range(k)}
    F = {(i, t): next(cnt) for i in range(N, W) for t in range(4)}
    cl = []
    def val(i, r): return rows[r][i] if i < N else None
    for i in range(N, W):
        ps = [S[j, k, i] for k in range(i) for j in range(k)]
        cl.append(ps)
        for a in range(len(ps)):
            for b in range(a + 1, len(ps)): cl.append([-ps[a], -ps[b]])
        for bad in BAD: cl.append([(-F[i, t] if bad[t] else F[i, t]) for t in range(4)])
        for k in range(i):
            for j in range(k):
                sv = S[j, k, i]
                for r in range(R):
                    for p in (0, 1):
                        for q in (0, 1):
                            base = [-sv]
                            for (u, pv) in ((j, p), (k, q)):
                                if u < N:
                                    if rows[r][u] != pv: base = None; break
                                else: base.append(-X[u, r] if pv else X[u, r])
                            if base is None: continue
                            f = F[i, 2 * p + q]
                            cl.append(base + [-X[i, r], f]); cl.append(base + [X[i, r], -f])
    G = {}
    for h, tg in enumerate(targets):
        opts = []
        for i in range(W):
            if i < N:
                if all(rows[r][i] == tg[r] for r in range(R)): G[h, i] = next(cnt); opts.append(G[h, i])
            else:
                g = next(cnt); G[h, i] = g; opts.append(g)
                for r in range(R): cl.append([-g, X[i, r] if tg[r] else -X[i, r]])
        if not opts: return None
        cl.append(opts)
    # every non-output gate is used
    for i in range(N, W):
        users = [S[j, k, u] for u in range(i + 1, W) for k in range(u) for j in range(k) if j == i or k == i]
        outs = [G[h, i] for h in range(len(targets))]
        cl.append(users + outs)
    sol = Solver(name=solver, bootstrap_with=cl)
    if not sol.solve(): return None
    m = set(l for l in sol.get_model() if l > 0)
    gates = []
    for i in range(N, W):
        jk = [(j, k) for k in range(i) for j in range(k) if S[j, k, i] in m][0]
        gates.append((jk[0], jk[1], tuple(1 if F[i, t] in m else 0 for t in range(4))))
    outs = [[i for i in range(W) if (h, i) in G and G[h, i] in m][0] for h in range(len(targets))]
    return gates, outs

def minimize(rows, targets, lo=0, hi=40):
    s = lo
    while s <= hi:
        t = time.time(); r = solve(rows, targets, s)
        print(f'  s={s}: {"SAT" if r else "UNSAT"} ({time.time()-t:.1f}s)', flush=True)
        if r: return s, r
        s += 1
