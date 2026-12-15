"""SAT adversary for n=2: does there exist a circuit of exactly s gates (normal form, all classes distinct, non-trivial, every gate used)
that sorts w-bit keys and has kills <= B under EVERY item of a given menu?  (kills = #gates whose restricted class is trivial or equals the
restricted class of an earlier gate; exact because all gate classes are distinct.)
usage: adv_sat.py w s B [menu: all|Z|ZD ...] [timeout]"""
import sys, os, itertools, json, time, threading
HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'search'))
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
import tk, kf

def keyvals(x, w):
    a = 0; b = 0
    for j in range(w):
        a = 2 * a + ((x >> j) & 1); b = 2 * b + ((x >> (w + j)) & 1)
    return a, b

def targets(w):
    R = 1 << (2 * w); T = [[0] * R for _ in range(2 * w)]
    for x in range(R):
        a, b = keyvals(x, w); mn, mx = min(a, b), max(a, b)
        for j in range(w):
            T[j][x] = (mn >> (w - 1 - j)) & 1; T[w + j][x] = (mx >> (w - 1 - j)) & 1
    return T

def solve(w, s, B, items, tmo=110, extra_out_dist=True, forbid=(), cube=None, symbrk=False, fixed=None):
    import time as _t0; _T0 = _t0.time()
    N = 2 * w; R = 1 << N; W = N + s
    T = targets(w)
    comp = [t[0] for t in T]; Tn = [[b ^ c for b in t] for t, c in zip(T, comp)]
    inp = [[(x >> p) & 1 for x in range(R)] for p in range(N)]
    cnt = itertools.count(1)
    X = {(i, t): next(cnt) for i in range(N, W) for t in range(1, R)}
    S = {(i, j, k): next(cnt) for i in range(N, W) for k in range(i) for j in range(k)}
    F = {(i, p, q): next(cnt) for i in range(N, W) for (p, q) in ((0, 1), (1, 0), (1, 1))}
    G = {}; cl = []
    for h, t in enumerate(Tn):
        opts = []
        for i in range(W):
            if i < N:
                if inp[i] == t: G[h, i] = next(cnt); opts.append(G[h, i])
            else:
                G[h, i] = next(cnt); opts.append(G[h, i])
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
    import time as _t; print('t after gate clauses', round(_t.time()-_T0,1), len(cl), file=sys.stderr, flush=True)
    # gate tables: not equal to an input variable class (var tables normalised: var p has row0=0 already)
    for i in range(N, W):
        for p in range(N):
            cl.append([(-X[i, r] if inp[p][r] else X[i, r]) for r in range(1, R)])
    inpv = inp
    FT = {'X': [inpv[0][r]^inpv[w][r] for r in range(R)], 'P': [inpv[0][r]&(1-inpv[w][r]) for r in range(R)], 'Q': [(1-inpv[0][r])&inpv[w][r] for r in range(R)]}
    Mset = set()
    if 'M' in forbid: Mset |= {0, w}
    if 'a' in forbid: Mset |= {0}
    if 'b' in forbid: Mset |= {w}
    Nset = set()          # variables that no XOR-type gate may read
    if 'N' in forbid: Nset |= {0, w}
    if 'V' in forbid: Nset |= {0}
    if 'U' in forbid: Nset |= {w}
    for i in range(N, W):
        for k in range(i):
            for j in range(k):
                jx = j in (0, w); kx = k in (0, w)
                if jx and kx and Mset:
                    cl.append([-S[i, j, k], -F[i, 0, 1], F[i, 1, 0]]); cl.append([-S[i, j, k], F[i, 0, 1], -F[i, 1, 0]])
                    cl.append([-S[i, j, k], -F[i, 0, 1], -F[i, 1, 0], F[i, 1, 1]])
                elif (jx or kx) and not (jx and kx):
                    v = j if jx else k
                    if v in Mset:
                        cl.append([-S[i, j, k], F[i, 0, 1]]); cl.append([-S[i, j, k], F[i, 1, 0]]); cl.append([-S[i, j, k], -F[i, 1, 1]])
                if (jx or kx) and (j in Nset or k in Nset):
                    cl.append([-S[i, j, k], -F[i, 0, 1], -F[i, 1, 0], F[i, 1, 1]])
    for nm in forbid:
        if nm in ('N', 'M', 'a', 'b', 'V', 'U'): continue
        t = FT[nm]
        for i in range(N, W):
            cl.append([(-X[i, r] if t[r] else X[i, r]) for r in range(1, R)])
    # pairwise distinct gate tables
    for i in range(N, W):
        for j in range(N, i):
            ds = []
            for r in range(1, R):
                d = next(cnt); ds.append(d)
                cl.append([-d, X[i, r], X[j, r]]); cl.append([-d, -X[i, r], -X[j, r]])
            cl.append(ds)
    print('t after distinct', round(_t.time()-_T0,1), len(cl), file=sys.stderr, flush=True)
    # kills
    for k, it in enumerate(items):
        rho = it['rho']; surv = [v for v in range(N) if v not in rho]; m = len(surv)
        # tk variable v <-> kf variable v: input bit position in X rows: row index x has bit p = (x>>p)&1 for var p  (our inp[p]) -> own layout
        idx = []
        for r in range(1 << m):
            val = {v: (r >> kk) & 1 for kk, v in enumerate(surv)}
            for v, sb in rho.items(): val[v] = sb[1] if sb[0] == 'c' else val[sb[1]] ^ sb[2]
            idx.append(sum(val[v] << v for v in range(N)))
        Y = {}
        for i in range(N, W):
            for r in range(1, 1 << m):
                if idx[r] == idx[0]: raise Exception('noninjective')
                y = next(cnt); Y[i, r] = y
                a = X[i, idx[r]] if idx[r] != 0 else None
                b = X[i, idx[0]] if idx[0] != 0 else None
                # y = a xor b (missing = 0)
                if a is None and b is None: cl.append([-y])
                elif b is None: cl.append([-y, a]); cl.append([y, -a])
                elif a is None: cl.append([-y, b]); cl.append([y, -b])
                else:
                    cl += [[-y, a, b], [-y, -a, -b], [y, -a, b], [y, a, -b]]
        lost = {}
        pats = [[0] * (1 << m)] + [[(r >> s_) & 1 for r in range(1 << m)] for s_ in range(m)]
        for i in range(N, W):
            lv = next(cnt); lost[i] = lv
            for P in pats:
                cl.append([lv] + [(Y[i, r] if P[r] == 0 else -Y[i, r]) for r in range(1, 1 << m)])
            for j in range(N, i):
                ds = []
                for r in range(1, 1 << m):
                    d = next(cnt); ds.append(d)
                    cl.append([-d, Y[i, r], Y[j, r]]); cl.append([-d, -Y[i, r], -Y[j, r]])
                cl.append([lv] + ds)
        lits = [lost[i] for i in range(N, W)]
        enc = CardEnc.atmost(lits=lits, bound=B, top_id=next(cnt) + 100000 + len(cl), encoding=EncType.seqcounter)
        cnt = itertools.count(max([next(cnt)] + [abs(l) for c in enc.clauses for l in c]) + 1)
        cl += enc.clauses
    if fixed:   # fixed: list of truth tables (length R, row index = SAT row) for gates N, N+1, ...
        for q, tab in enumerate(fixed):
            tb = [b ^ tab[0] for b in tab]
            for r in range(1, R): cl.append([X[N + q, r] if tb[r] else -X[N + q, r]])
    if symbrk and not fixed:   # Knuth: adjacent gates that are independent appear in lexicographic order of their input pairs
        for i in range(N + 1, W):
            for k in range(i):
                for j in range(k):
                    if i - 1 in (j, k): continue
                    for k2 in range(i - 1):
                        for j2 in range(k2):
                            if (k, j) < (k2, j2): cl.append([-S[i, j, k], -S[i - 1, j2, k2]])
    if cube:   # exact number of gates reading x (var 0) resp. y (var w); a value >= 7 means "at least 7"
        top = max(abs(l) for c_ in cl for l in c_) + 1
        for nm, var in (('nx', 0), ('ny', w)):
            if cube.get(nm) is None: continue
            rd = []
            for i in range(N, W):
                r = top; top += 1; rd.append(r)
                pairs = [S[i, j, k] for k in range(i) for j in range(k) if var in (j, k)]
                cl.append([-r] + pairs)
                for p_ in pairs: cl.append([-p_, r])
            v = cube[nm]
            enc = (CardEnc.atleast(lits=rd, bound=v, top_id=top, encoding=EncType.seqcounter) if v >= 7
                   else CardEnc.equals(lits=rd, bound=v, top_id=top, encoding=EncType.seqcounter))
            cl += enc.clauses; top = max([top] + [abs(l) for c_ in enc.clauses for l in c_]) + 1
    print('t before solver', round(_t.time()-_T0,1), len(cl), file=sys.stderr, flush=True)
    sol = Solver(name='cadical153', bootstrap_with=cl)
    t0 = time.time()
    timer = threading.Timer(tmo, lambda: sol.interrupt()); timer.start()
    ok = sol.solve_limited(expect_interrupt=True)
    timer.cancel(); dt = time.time() - t0
    if ok is None: return 'TIMEOUT', None, dt
    if not ok: return 'UNSAT', None, dt
    mdl = set(l for l in sol.get_model() if l > 0)
    gates = []
    for i in range(N, W):
        (j, k), = [(j, k) for k in range(i) for j in range(k) if S[i, j, k] in mdl]
        tt = [0, int(F[i, 0, 1] in mdl), int(F[i, 1, 0] in mdl), int(F[i, 1, 1] in mdl)]
        gates.append([j, k, tt])
    outs = [[i for i in range(W) if (h, i) in G and G[h, i] in mdl][0] for h in range(len(Tn))]
    flip = set(o for o, c in zip(outs, comp) if c)
    for gi, g in enumerate(gates):
        j, k, tt = g; nt = [0] * 4
        for b in (0, 1):
            for c in (0, 1):
                v = tt[2 * (b ^ (j in flip)) + (c ^ (k in flip))]
                nt[2 * b + c] = v ^ ((N + gi) in flip)
        g[2] = nt
    return 'SAT', {'n': 2, 'w': w, 'size': s, 'gates': gates, 'outputs': outs}, dt

def to_tk(c):
    return {'n': 2, 'w': c['w'], 'gates': [(tuple(op), a, b) for a, b, op in c['gates']], 'outputs': c['outputs']}


if __name__ == '__main__':
    w, s_, B = map(int, sys.argv[1:4]); which = sys.argv[4]; tmo = int(sys.argv[5]); forbid = sys.argv[6] if len(sys.argv) > 6 else ''
    items = tk.menu(w)
    if which == 'top': items = [i for i in items if i['name'] in ('Z0=0', 'Z0=1')]
    if which == 'h1':   # all four single top-variable fixings
        items = [{'name': f'{"xy"[k]}={c}', 'rho': {(0 if k == 0 else w): ('c', c)}} for k in (0, 1) for c in (0, 1)]
    if which == 'z0':
        items = [i for i in items if i['name'] == 'Z0=0']
    if which == 'xonly':
        items = [{'name': f'x={c}', 'rho': {0: ('c', c)}} for c in (0, 1)]
    if which == 'topall': items = [i for i in items if i['j'] == 0]
    res, c, dt = solve(w, s_, B, items, tmo, forbid=[ch for ch in forbid])
    out = {'w': w, 's': s_, 'B': B, 'menu': which, 'forbid': forbid, 'items': len(items), 'result': res, 'time': round(dt, 1)}
    if c:
        tc = to_tk(c); cols = kf.evaluate(tc); assert kf.sort_ok(tc, cols)
        r = tk.run_menu(tc, tk.menu(w), cols)
        out['circuit'] = c; out['N'] = tk.N_of(cols, 2 * w); out['kills'] = {n: k for n, k, v in r}
        out['single'] = {f'{"xy"[k]}={cc}': tk.kills(tc, cols, {(0 if k == 0 else w): ('c', cc)}) for k in (0, 1) for cc in (0, 1)}
    print(json.dumps(out))
