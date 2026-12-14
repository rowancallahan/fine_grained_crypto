"""SAT adversary for n keys of w bits (generalises twokey/adv_sat.py). Circuit of exactly s B2 gates (normal form f(0,0)=0 up to complement,
pairwise distinct non-trivial classes, every gate used), outputs = sorted keys (ascending, MSB first, up to complement), kills <= B under
every item of the layer menu (Z only, or Z+EQ).  Key i bit j = var i*w+j (j=0 MSB).
usage: adv_sat_n.py n w s B menu(none|Z|all) [timeout=120]   (B ignored when menu=none)"""
import sys, itertools, json, time, threading
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def targets(n, w):
    N = n * w; R = 1 << N; T = [[0] * R for _ in range(N)]
    for x in range(R):
        ks = sorted(sum(((x >> (i * w + j)) & 1) << (w - 1 - j) for j in range(w)) for i in range(n))
        for i, k in enumerate(ks):
            for j in range(w): T[i * w + j][x] = (k >> (w - 1 - j)) & 1
    return T

def menu(n, w, which):
    items = []
    for j in range(w):
        for c in (0, 1): items.append(('Z%d%d' % (j, c), {i * w + j: ('c', c) for i in range(n)}))
    if which == 'all':
        for j in range(w): items.append(('EQ%d' % j, {i * w + j: ('v', j, 0) for i in range(1, n)}))
    return items

def solve(n, w, s, B, items, tmo=120):
    N = n * w; R = 1 << N; W = N + s
    T = targets(n, w)
    comp = [t[0] for t in T]; Tn = [[b ^ c for b in t] for t, c in zip(T, comp)]
    inp = [[(x >> p) & 1 for x in range(R)] for p in range(N)]
    cnt = itertools.count(1); nv = lambda: next(cnt)
    X = {(i, t): nv() for i in range(N, W) for t in range(1, R)}
    S = {(i, j, k): nv() for i in range(N, W) for k in range(i) for j in range(k)}
    F = {(i, p, q): nv() for i in range(N, W) for (p, q) in ((0, 1), (1, 0), (1, 1))}
    G = {}; cl = []
    for h, t in enumerate(Tn):
        opts = []
        for i in range(W):
            if i < N:
                if inp[i] == t: G[h, i] = nv(); opts.append(G[h, i])
            else:
                G[h, i] = nv(); opts.append(G[h, i])
                for r in range(1, R): cl.append([-G[h, i], X[i, r] if t[r] else -X[i, r]])
        cl.append(opts)
    def xl(i, r, val):
        if i < N: return [] if inp[i][r] == val else None
        return [-X[i, r]] if val else [X[i, r]]
    for i in range(N, W):
        sel = [S[i, j, k] for k in range(i) for j in range(k)]
        cl.append(sel)
        for a, b in itertools.combinations(sel, 2): cl.append([-a, -b])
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
                                else: cl.append(c0 + [-F[i, b, c] if a == 0 else F[i, b, c]])
        use = [S[i2, j, k] for i2 in range(i + 1, W) for k in range(i2) for j in range(k) if i in (j, k)]
        use += [G[h, i] for h in range(len(Tn)) if (h, i) in G]
        cl.append(use)
    # symmetry breaking: topological order. consecutive gates: if gate i+1 does not use gate i, colex(pair i+1) >= colex(pair i)
    for i in range(N, W - 1):
        for k in range(i):
            for j in range(k):
                for k2 in range(i + 1):
                    for j2 in range(k2):
                        if i in (j2, k2): continue
                        if (k2, j2) < (k, j): cl.append([-S[i, j, k], -S[i + 1, j2, k2]])
    for i in range(N, W):
        for p in range(N):
            cl.append([(-X[i, r] if inp[p][r] else X[i, r]) for r in range(1, R)])
    for i in range(N, W):
        for j in range(N, i):
            ds = []
            for r in range(1, R):
                d = nv(); ds.append(d)
                cl.append([-d, X[i, r], X[j, r]]); cl.append([-d, -X[i, r], -X[j, r]])
            cl.append(ds)
    for name, rho in items:
        surv = [v for v in range(N) if v not in rho]; m = len(surv)
        idx = []
        for r in range(1 << m):
            val = {v: (r >> kk) & 1 for kk, v in enumerate(surv)}
            for v, sb in rho.items(): val[v] = sb[1] if sb[0] == 'c' else val[sb[1]] ^ sb[2]
            idx.append(sum(val[v] << v for v in range(N)))
        Y = {}
        for i in range(N, W):
            for r in range(1, 1 << m):
                y = nv(); Y[i, r] = y
                a = X[i, idx[r]] if idx[r] != 0 else None
                b = X[i, idx[0]] if idx[0] != 0 else None
                if a is None and b is None: cl.append([-y])
                elif b is None: cl.append([-y, a]); cl.append([y, -a])
                elif a is None: cl.append([-y, b]); cl.append([y, -b])
                else: cl += [[-y, a, b], [-y, -a, -b], [y, -a, b], [y, a, -b]]
        lost = {}
        pats = [[0] * (1 << m)] + [[(r >> s_) & 1 for r in range(1 << m)] for s_ in range(m)]
        for i in range(N, W):
            lv = nv(); lost[i] = lv
            for P in pats: cl.append([lv] + [(Y[i, r] if P[r] == 0 else -Y[i, r]) for r in range(1, 1 << m)])
            for j in range(N, i):
                ds = []
                for r in range(1, 1 << m):
                    d = nv(); ds.append(d)
                    cl.append([-d, Y[i, r], Y[j, r]]); cl.append([-d, -Y[i, r], -Y[j, r]])
                cl.append([lv] + ds)
        top = next(cnt) + 10
        enc = CardEnc.atmost(lits=[lost[i] for i in range(N, W)], bound=B, top_id=top, encoding=EncType.seqcounter)
        cl += enc.clauses
        cnt = itertools.count(max([top] + [abs(l) for c in enc.clauses for l in c]) + 1)
    sol = Solver(name='cadical153', bootstrap_with=cl)
    t0 = time.time()
    # CaDiCaL cannot be interrupted from python: hard watchdog process kills us at the cap and prints 'unknown'
    import subprocess, os
    msg = json.dumps({'n': n, 'w': w, 's': s, 'B': B if items else None, 'result': 'unknown', 'time': tmo})
    wd = subprocess.Popen(['sh', '-c', 'sleep %d; echo \'%s\'; kill -9 %d' % (tmo, msg, os.getpid())])
    ok = sol.solve()
    wd.kill(); dt = time.time() - t0
    if ok is None: return 'unknown', None, dt
    if not ok: return 'UNSAT', None, dt
    mdl = set(l for l in sol.get_model() if l > 0)
    gates = []
    for i in range(N, W):
        (j, k), = [(j, k) for k in range(i) for j in range(k) if S[i, j, k] in mdl]
        gates.append((j, k, (0, int(F[i, 0, 1] in mdl), int(F[i, 1, 0] in mdl), int(F[i, 1, 1] in mdl))))
    outs = [[i for i in range(W) if (h, i) in G and G[h, i] in mdl][0] for h in range(len(Tn))]
    return 'SAT', {'gates': gates, 'outputs': outs, 'comp': comp}, dt

def tables(n, w, c):
    N = n * w; R = 1 << N
    wires = [sum(((x >> p) & 1) << x for x in range(R)) for p in range(N)]
    full = (1 << R) - 1
    for j, k, tt in c['gates']:
        a, b = wires[j], wires[k]; t = 0
        for bb in (0, 1):
            for cc in (0, 1):
                if tt[2 * bb + cc]: t |= (a if bb else full ^ a) & (b if cc else full ^ b)
        wires.append(t)
    return wires

def verify(n, w, c, items):
    """independent check: sorter correct up to complement; true kills per item"""
    N = n * w; R = 1 << N; full = (1 << R) - 1
    wires = tables(n, w, c); T = targets(n, w)
    for h, o in enumerate(c['outputs']):
        tv = sum(T[h][x] << x for x in range(R))
        assert wires[o] in (tv, full ^ tv), 'not sorter'
    def norm(t, m):  # class up to complement on 2^m rows
        return min(t, ((1 << (1 << m)) - 1) ^ t)
    def restr(t, rho):
        surv = [v for v in range(N) if v not in rho]; m = len(surv); r2 = 0
        for r in range(1 << m):
            val = {v: (r >> kk) & 1 for kk, v in enumerate(surv)}
            for v, sb in rho.items(): val[v] = sb[1] if sb[0] == 'c' else val[sb[1]] ^ sb[2]
            r2 |= ((t >> sum(val[v] << v for v in range(N))) & 1) << r
        return r2, m
    gw = wires[N:]; res = {}
    for name, rho in items:
        surv = [v for v in range(N) if v not in rho]; m = len(surv)
        triv = {0, (1 << (1 << m)) - 1}
        for kk in range(m):
            v = sum(((r >> kk) & 1) << r for r in range(1 << m)); triv |= {v, ((1 << (1 << m)) - 1) ^ v}
        cls = set()
        for t in gw:
            r2, _ = restr(t, rho)
            if r2 not in triv: cls.add(norm(r2, m))
        res[name] = len(gw) - len(cls)   # N - N(F|rho), N = s (distinct non-trivial)
    N0 = len({min(t, full ^ t) for t in gw})
    return N0, res

if __name__ == '__main__':
    n, w, s = map(int, sys.argv[1:4]); B = int(sys.argv[4]); which = sys.argv[5]
    tmo = int(sys.argv[6]) if len(sys.argv) > 6 else 120
    items = menu(n, w, which) if which != 'none' else []
    res, c, dt = solve(n, w, s, B, items, tmo)
    out = {'n': n, 'w': w, 's': s, 'B': B if items else None, 'menu': which, 'result': res, 'time': round(dt, 1)}
    if c:
        N0, kills = verify(n, w, c, menu(n, w, 'all'))
        out.update(circuit=c, N=N0, kills=kills, true_max_Z=max(v for k, v in kills.items() if k[0] == 'Z'), true_max_all=max(kills.values()))
    print(json.dumps(out))
