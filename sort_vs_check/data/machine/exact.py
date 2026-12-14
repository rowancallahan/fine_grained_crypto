"""Exact B2 synthesis by SAT (Kojevnikov-Kulikov-Yaroslavtsev / Knuth encoding, as in
data/search/sat.py), generalised to arbitrary multi-output functions given on a subset of rows
(rows not listed are don't-cares).

synth(N, rows, T, s, timeout) -> ('SAT', gates, outputs) | ('UNSAT',) | ('TIMEOUT',)
  rows: list of distinct input integers (bit p = input p); T[h][r] = target of output h on rows[r].
"""
import itertools
from pysat.solvers import Solver


def _synth(N, rows, T, s, solver='cadical153', symmetry=True):
    # translate so that row 0 is the all-zero input
    r0 = rows[0]
    trows = [x ^ r0 for x in rows]
    R = len(trows)
    inp = [[(x >> p) & 1 for x in trows] for p in range(N)]
    comp = [t[0] for t in T]
    Tn = [[b ^ c for b in t] for t, c in zip(T, comp)]
    W = N + s
    cnt = itertools.count(1)
    X = {(i, r): next(cnt) for i in range(N, W) for r in range(1, R)}
    S = {(i, j, k): next(cnt) for i in range(N, W) for k in range(i) for j in range(k)}
    F = {(i, p, q): next(cnt) for i in range(N, W) for (p, q) in ((0, 1), (1, 0), (1, 1))}
    G = {}
    cl = []
    for h, t in enumerate(Tn):
        opts = []
        for i in range(W):
            if i < N:
                # an output may be an input wire only if it equals it exactly (untranslated)
                if not comp[h] and not ((r0 >> i) & 1) and inp[i] == t:
                    G[h, i] = next(cnt); opts.append(G[h, i])
            else:
                G[h, i] = next(cnt); opts.append(G[h, i])
                for r in range(1, R):
                    cl.append([-G[h, i], X[i, r] if t[r] else -X[i, r]])
        if not opts:
            return ('UNSAT',)
        cl.append(opts)

    def xl(i, r, val):
        if r == 0:
            return [] if val == 0 else None
        if i < N:
            return [] if inp[i][r] == val else None
        return [-X[i, r]] if val else [X[i, r]]

    for i in range(N, W):
        sel = [S[i, j, k] for k in range(i) for j in range(k)]
        cl.append(sel)
        for a, b in itertools.combinations(sel, 2):
            cl.append([-a, -b])
        f01, f10, f11 = F[i, 0, 1], F[i, 1, 0], F[i, 1, 1]
        cl.append([f01, f10, f11]); cl.append([f01, -f10, -f11]); cl.append([-f01, f10, -f11])
        for k in range(i):
            for j in range(k):
                sv = S[i, j, k]
                for r in range(1, R):
                    for a in (0, 1):
                        for b in (0, 1):
                            for c in (0, 1):
                                lj = xl(j, r, b); lk = xl(k, r, c)
                                if lj is None or lk is None: continue
                                c0 = [-sv] + xl(i, r, a) + lj + lk
                                if (b, c) == (0, 0):
                                    if a == 0: continue
                                    cl.append(c0)
                                else:
                                    cl.append(c0 + [-F[i, b, c] if a == 0 else F[i, b, c]])
        use = [S[i2, j, k] for i2 in range(i + 1, W) for k in range(i2) for j in range(k) if i in (j, k)]
        use += [G[h, i] for h in range(len(Tn))]
        cl.append(use)
    if symmetry:
        for i in range(N, W - 1):
            for k in range(i):
                for j in range(k):
                    for k2 in range(i):
                        for j2 in range(k2):
                            if (k2, j2) < (k, j):
                                cl.append([-S[i, j, k], -S[i + 1, j2, k2]])
    sol = Solver(name=solver, bootstrap_with=cl)
    ok = sol.solve()
    if not ok:
        sol.delete(); return ('UNSAT',)
    m = set(l for l in sol.get_model() if l > 0)
    sol.delete()
    gates = []
    for i in range(N, W):
        (j, k), = [(j, k) for k in range(i) for j in range(k) if S[i, j, k] in m]
        tt = [0, int(F[i, 0, 1] in m), int(F[i, 1, 0] in m), int(F[i, 1, 1] in m)]
        gates.append([j, k, tt])
    outs = [[i for i in range(W) if (h, i) in G and G[h, i] in m][0] for h in range(len(Tn))]
    # undo output complementation and input translation
    flipw = set(p for p in range(N) if (r0 >> p) & 1)
    flipg = set(o for o, c in zip(outs, comp) if c)
    assert not (flipg & set(o for o, c in zip(outs, comp) if not c))
    for gi, g in enumerate(gates):
        j, k, tt = g
        fj = (j in flipw) or (j in flipg)
        fk = (k in flipw) or (k in flipg)
        g[2] = [tt[2 * (b ^ fj) + (c ^ fk)] ^ ((N + gi) in flipg) for b in (0, 1) for c in (0, 1)]
    return ('SAT', gates, outs)


def check_synth(N, rows, T, gates, outs):
    for r, x in enumerate(rows):
        v = [(x >> p) & 1 for p in range(N)]
        for a, b, tt in gates:
            v.append(tt[2 * v[a] + v[b]])
        for h, o in enumerate(outs):
            assert v[o] == T[h][r], (r, h)
    return True


def _worker(q, args):
    q.put(_synth(*args))


def synth(N, rows, T, s, timeout=None, solver='cadical153', symmetry=True):
    """runs in a child process so that a timeout can kill the solver"""
    import multiprocessing as mp
    if timeout is None:
        return _synth(N, rows, T, s, solver, symmetry)
    ctx = mp.get_context('fork')
    q = ctx.Queue()
    pr = ctx.Process(target=_worker, args=(q, (N, rows, T, s, solver, symmetry)))
    pr.start()
    try:
        res = q.get(timeout=timeout)
    except Exception:
        res = ('TIMEOUT',)
    pr.terminate(); pr.join()
    return res
