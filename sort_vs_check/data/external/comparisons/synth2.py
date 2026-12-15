"""synth2: exact B2 synthesis with normal-form gates (f(0,0)=0, every wire 0 on the all-zero row; outputs matched up to complement)
and gate-order symmetry breaking.  Same interface as synth.solve.  Requires row 0 of `rows` to be the all-zero input and no output equal to an input."""
import itertools
from pysat.solvers import Solver
NORMAL_OPS = [(0,0,0,1),(0,0,1,0),(0,1,0,0),(0,1,1,0),(0,1,1,1)]   # AND, a&~b, ~a&b, XOR, OR   (index 2p+q)
def solve(rows, targets, s, solver='cadical153'):
    R = len(rows); N = len(rows[0]); W = N + s
    assert all(v == 0 for v in rows[0])
    cnt = itertools.count(1)
    X = {(i, r): next(cnt) for i in range(N, W) for r in range(1, R)}
    S = {(j, k, i): next(cnt) for i in range(N, W) for k in range(i) for j in range(k)}
    OPV = {(i, o): next(cnt) for i in range(N, W) for o in range(len(NORMAL_OPS))}
    cl = []
    for i in range(N, W):
        ps = [S[j, k, i] for k in range(i) for j in range(k)]
        cl.append(ps)
        for a in range(len(ps)):
            for b in range(a + 1, len(ps)): cl.append([-ps[a], -ps[b]])
        ov = [OPV[i, o] for o in range(len(NORMAL_OPS))]
        cl.append(ov)
        for a in range(len(ov)):
            for b in range(a + 1, len(ov)): cl.append([-ov[a], -ov[b]])
        for k in range(i):
            for j in range(k):
                sv = S[j, k, i]
                for r in range(1, R):
                    for o, op in enumerate(NORMAL_OPS):
                        for p in (0, 1):
                            for q in (0, 1):
                                base = [-sv, -OPV[i, o]]
                                skip = False
                                for (u, pv) in ((j, p), (k, q)):
                                    if u < N:
                                        if rows[r][u] != pv: skip = True; break
                                    else: base.append(-X[u, r] if pv else X[u, r])
                                if skip: continue
                                res = op[2 * p + q]
                                cl.append(base + [X[i, r] if res else -X[i, r]])
    # symmetry breaking: consecutive gates: if gate i+1 does not read gate i then pair(i) <= pair(i+1) lexicographically on (k,j)
    for i in range(N, W - 1):
        for k in range(i):
            for j in range(k):
                for k2 in range(i + 1):
                    for j2 in range(k2):
                        if k2 == i or j2 == i: continue
                        if (k2, j2) < (k, j): cl.append([-S[j, k, i], -S[j2, k2, i + 1]])
    # outputs: wire value equal to target (normalised so that target at row 0 is 0), up to complement
    G = {}
    for h, tg in enumerate(targets):
        flip = tg[0]; t = [b ^ flip for b in tg]
        opts = []
        for i in range(N, W):
            g = next(cnt); G[h, i] = g; opts.append(g)
            for r in range(1, R): cl.append([-g, X[i, r] if t[r] else -X[i, r]])
        for i in range(N):
            assert not all(rows[r][i] == t[r] for r in range(R))
        cl.append(opts)
    for i in range(N, W):
        users = [S[j, k, u] for u in range(i + 1, W) for k in range(u) for j in range(k) if j == i or k == i]
        cl.append(users + [G[h, i] for h in range(len(targets))])
    sol = Solver(name=solver, bootstrap_with=cl)
    if not sol.solve(): return None
    m = set(l for l in sol.get_model() if l > 0)
    gates = []
    for i in range(N, W):
        jk = [(j, k) for k in range(i) for j in range(k) if S[j, k, i] in m][0]
        o = [o for o in range(len(NORMAL_OPS)) if OPV[i, o] in m][0]
        gates.append((jk[0], jk[1], NORMAL_OPS[o]))
    outs = [[i for i in range(N, W) if G[h, i] in m][0] for h in range(len(targets))]
    return gates, outs
