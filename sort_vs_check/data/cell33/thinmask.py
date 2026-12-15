"""Exhaustive test of ThinMaskedOpen3 (SortVsCheck/Cell33Eight.lean) on every stored 3-key B2 circuit
family with 2 or 3 bits per key (Lean widths w+2 = 2, 3), plus the dual (c = 1) version of each family.

For every family S (the set of gate functions), every top i with kill(top_i := 0) >= 3, S2 = S|top_i:=0,
tops a<b (x = top_a, y = top_b), every g in S2 (nontrivial, not Sym2(x,y)), t in {x,y} (t' the other),
we check exactly the hypotheses of the Lean Prop:
  H_g   : forall c, Triv(g|t:=c) or exists h in S2, nontriv, Sym2(x,y), norm(h|t:=c) = norm(g|t:=c)
  H_K   : |KSet S2 x y g| = 3   (= {norm g} u norm of nontrivial members that are functions of (x,y) alone)
  H_M   : Masked t' false (S2|t:=false)   (Lean definition, CheckerExact.lean:146, implemented verbatim)
and report conclusion  N(S2) - N(S2|x:=0|y:=0) >= 5.   Also reports the sub-statistics (first-bad g only).
usage: python3 thinmask.py [files]   (default: all stored n=3, w in {2,3} families)"""
import sys, os, glob, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'keyfix'))
import kf

def load(path):
    try: c = json.load(open(path))
    except Exception: return None
    if isinstance(c, dict) and 'nx' in c and 'ny' in c:       # blockzero format (as strat5_lib.load_bz)
        d = c
        if 'w' not in d: return None
        n, ny, w = d['nx'], d['ny'], d['w']; V = n + ny; m = {0: -1}
        for i in range(n):
            for j in range(w): m[(ny + 1 + i) if j == 0 else (1 + i * (w - 1) + (j - 1))] = i * w + j
        gates = []
        for k, (op, a, b) in enumerate(d['gates']):
            if op == 'xor': o = (0, 1, 1, 0)
            else:
                i, j = int(op[3]), int(op[4]); o = tuple(int(((p ^ i) & (q ^ j))) for p in (0, 1) for q in (0, 1))
            gates.append((o, m[a], m[b])); m[1 + V + k] = V + k
        c = {'n': n, 'w': w, 'gates': gates, 'outputs': [m[x] for x in d['outputs']]}
        if c['n'] == 3 and c['w'] in (2, 3): return c
        return None
    if not (isinstance(c, dict) and isinstance(c.get('gates'), list) and c.get('n') == 3 and c.get('w') in (2, 3)): return None
    try: c['gates'] = [(tuple(op), a, b) for op, a, b in c['gates']]
    except Exception: return None
    return c

def files():
    base = os.path.join(HERE, '..')
    fs = sorted(glob.glob(os.path.join(base, '**', '*.json'), recursive=True))
    return [f for f in fs if load(f) is not None]

class Ctx:
    def __init__(self, V):
        self.V = V; self.R = 1 << V; self.idx = np.arange(self.R)
        self.setmap = {}
        self.X = [((self.idx >> (V - 1 - v)) & 1).astype(np.uint8) for v in range(V)]
        self.flip = {v: self.idx ^ (1 << (V - 1 - v)) for v in range(V)}
        self.zero = np.zeros(self.R, np.uint8); self.one = np.ones(self.R, np.uint8)
        self.atoms = [self.zero, self.one] + self.X
        self.triv = set()
        for v in range(V): self.triv.add(self.X[v].tobytes()); self.triv.add((1 - self.X[v]).tobytes())
        self.triv.add(self.zero.tobytes()); self.triv.add(self.one.tobytes())
    def sub(self, v, c):
        key = (v, c)
        if key not in self.setmap:
            m = 1 << (self.V - 1 - v); self.setmap[key] = (self.idx & ~m) | (m if c else 0)
        return self.setmap[key]
    def nm(self, f): return (1 - f).tobytes() if f[0] else f.tobytes()
    def isTriv(self, f): return f.tobytes() in self.triv
    def dep(self, f, v): return bool((f != f[self.flip[v]]).any())

def image(ctx, S, rho):
    out = {}
    for f in S:
        g = f
        for v, c in rho: g = g[ctx.sub(v, c)]
        out[g.tobytes()] = g
    return list(out.values())

def Ncls(ctx, S): return len({ctx.nm(f) for f in S if not ctx.isTriv(f)})

def sym2(ctx, f, x, y):
    # swap bits x,y of the index
    V = ctx.V; bx, by = V - 1 - x, V - 1 - y
    d = ((ctx.idx >> bx) ^ (ctx.idx >> by)) & 1
    perm = ctx.idx ^ (d << bx) ^ (d << by)
    return bool((f == f[perm]).all())

def two_var_only(ctx, f, x, y):
    return all(not ctx.dep(f, v) for v in range(ctx.V) if v not in (x, y))

def thru(ctx, t, g, f):
    z0 = ctx.sub(t, 0); fl = ctx.flip[t]
    mask = (ctx.idx == z0)          # rows with t = 0
    zi = ctx.idx[mask]; zj = fl[mask]
    same = g[zi] == g[zj]
    return bool((f[zi][same] == f[zj][same]).all())

def masked(ctx, tp, c, S, want_shapes=False):
    """Lean `Mask.Masked tp c S` verbatim (S = list of arrays).  With want_shapes: returns the list of witnesses
    (type, disj1, disj2); type 'xor' = g changes with t at every point (op(0,.), op(1,.) both bijections), 'and' = one of g|t:=0, g|t:=1 constant."""
    shapes = []
    z0 = ctx.sub(tp, 0); fl = ctx.flip[tp]
    rows = ctx.idx[ctx.idx == z0]                  # rows with t = 0
    rows1 = fl[rows]
    nontriv = [f for f in S if not ctx.isTriv(f)]
    if not nontriv: return shapes if want_shapes else False
    A = np.array(nontriv, np.uint8)
    chg = A[:, rows] != A[:, rows1]                # change matrix (nontriv x R/2)
    dep_f = chg.any(axis=1)
    nms = [ctx.nm(f) for f in nontriv]
    wires = ctx.atoms + S
    indep = [h for h in wires if not (h[rows] != h[rows1]).any()]
    for gi, g in enumerate(nontriv):
        if not dep_f[gi]: continue
        gc = chg[gi]
        # exists unary u0,u1 and indep wire h with g|t=b = u_b(h|t=b)
        ok = False
        for h in indep:
            good = True
            for b, rr in ((0, rows), (1, rows1)):
                gv = g[rr]; hv = h[rr]
                for hb in (0, 1):
                    gs = gv[hv == hb]
                    if gs.size and gs.min() != gs.max(): good = False; break
                if not good: break
            if good: ok = True; break
        if not ok: continue
        if (chg & ~gc).any(): continue            # Thru fails: some f changes with t where g does not
        ng = nms[gi]
        c1 = all(nms[k] == ng for k in range(len(nontriv)) if dep_f[k])
        gcv = g[ctx.sub(tp, 1 if c else 0)]
        c2 = not (gcv.min() == gcv.max())
        if c1 or c2:
            if not want_shapes: return True
            g1 = g[ctx.sub(tp, 1)]; g0 = g[ctx.sub(tp, 0)]
            const0 = g0.min() == g0.max(); const1 = g1.min() == g1.max()
            shapes.append(('and' if (const0 or const1) else 'xor', c1, c2))
    return shapes if want_shapes else False

def dual(c):
    """dual circuit: f -> not f(not .) : swap each gate op, complement its inputs/outputs; implemented at table level instead."""
    return None

def families(path):
    c = load(path); V = c['n'] * c['w']
    cols = kf.evaluate(c)
    ok = kf.sort_ok(c, cols) if c.get('outputs') else False
    return c, cols, ok

def analyse(path, verbose=False, need_hyp=True):
    c, cols, ok = families(path); V = c['n'] * c['w']; wp = c['w']
    ctx = Ctx(V); res = []
    G = [np.array(t, np.uint8) for t in cols[V:]]
    for version in ('c0', 'c1'):
        if version == 'c1': Gv = [(1 - g[::-1]) for g in G]   # dual: f -> not f(not x)
        else: Gv = G
        # S: distinct gate functions (trivial ones kept; atoms are free wires)
        S = list({g.tobytes(): g for g in Gv}.values())
        N0 = Ncls(ctx, S)
        tops = [i * wp for i in range(3)]
        for ii, ti in enumerate(tops):
            S2 = image(ctx, S, [(ti, 0)]); N2 = Ncls(ctx, S2)
            if need_hyp and N0 - N2 < 3: continue
            ra = [tp for tp in tops if tp != ti]; x, y = ra
            nonsym = [g for g in S2 if (not ctx.isTriv(g)) and not sym2(ctx, g, x, y)]
            if not nonsym: continue
            symnt = {}
            for h in S2:
                if not ctx.isTriv(h) and sym2(ctx, h, x, y): symnt.setdefault(ctx.nm(h), h)
            twovar = {ctx.nm(f) for f in S2 if not ctx.isTriv(f) and two_var_only(ctx, f, x, y)}
            conc = N2 - Ncls(ctx, image(ctx, S2, [(x, 0), (y, 0)])); symimg = {}; mcache = {}
            # first-bad g (circuit order of S2 is by gate order, approximate by first appearance in Gv images)
            order = {}
            for k, g in enumerate(Gv):
                gg = g
                gg = gg[ctx.sub(ti, 0)]
                order.setdefault(gg.tobytes(), k)
            for g in nonsym:
                for t, tq in ((x, y), (y, x)):
                    good = True
                    for cc in (0, 1):
                        gc = g[ctx.sub(t, cc)]
                        if ctx.isTriv(gc): continue
                        if (t, cc) not in symimg: symimg[(t, cc)] = {ctx.nm(hh[ctx.sub(t, cc)]) for hh in symnt.values()}
                        if ctx.nm(gc) not in symimg[(t, cc)]: good = False; break
                    if not good: continue
                    K = {ctx.nm(g)} | twovar
                    if len(K) != 3: continue
                    if t not in mcache:
                        S3 = image(ctx, S2, [(t, 0)])
                        sh = masked(ctx, tq, 0, S3, True)
                        if sh:
                            k1 = N2 - Ncls(ctx, S3); k2 = Ncls(ctx, S3) - Ncls(ctx, image(ctx, S3, [(tq, 0)]))
                            ndep = len({ctx.nm(f) for f in S3 if not ctx.isTriv(f) and ctx.dep(f, tq)})
                            indepn = {ctx.nm(f) for f in S3 if not ctx.isTriv(f) and not ctx.dep(f, tq)}
                            dn = {}
                            for f in S3:
                                if not ctx.isTriv(f) and ctx.dep(f, tq): dn.setdefault(ctx.nm(f), f)
                            ncol = 0
                            # exact Mask.TwoKill: classes of S3 grouped by norm of image under tq:=0; a dependent class `a` collapses iff its image
                            # is trivial or its group has a member outside the chosen pair {a1,a2}
                            grp = {}; allcls = {}
                            for f in S3:
                                if not ctx.isTriv(f): allcls.setdefault(ctx.nm(f), f)
                            for k, f in allcls.items():
                                im = f[ctx.sub(tq, 0)]
                                grp.setdefault(None if ctx.isTriv(im) else ctx.nm(im), []).append(k)
                            Cc = []
                            for k, f in dn.items():
                                im = f[ctx.sub(tq, 0)]
                                if ctx.isTriv(im) or ctx.nm(im) in indepn: ncol += 1
                                key_ = None if ctx.isTriv(im) else ctx.nm(im)
                                if key_ is None or len(grp[key_]) >= 2: Cc.append((k, key_))
                            twokill = False
                            if len(Cc) >= 3: twokill = True
                            elif len(Cc) == 2:
                                (k1_, g1_), (k2_, g2_) = Cc
                                ok_ = lambda k_, g_: g_ is None or any(m_ not in (k1_, k2_) for m_ in grp[g_])
                                twokill = ok_(k1_, g1_) and ok_(k2_, g2_)
                        else: k1 = k2 = ndep = ncol = twokill = None
                        mcache[t] = (sh, k1, k2, ndep, ncol, twokill)
                    sh, k1, k2, ndep, ncol, twokill = mcache[t]
                    if not sh: continue
                    res.append(dict(file=os.path.relpath(path, os.path.join(HERE, '..')), wp=wp, ver=version, i=ii, kill_i=N0 - N2, t=t, g=order.get(g.tobytes()),
                                    k1=k1, k2=k2, conc=conc, ndep=ndep, ncol=ncol, twokill=twokill, shapes=sorted(set(x[0] for x in sh)), m1=any(x[1] for x in sh), m2=any(x[2] for x in sh)))
    return res, ok

if __name__ == '__main__':
    need = True
    if sys.argv[1:2] == ['--nohyp']: need = False; sys.argv.pop(1)
    fs = sys.argv[1:] or files()
    tot = 0; inst = 0; mn = 10**9; bad = []; nsort = 0
    for f in fs:
        try: r, ok = analyse(f, need_hyp=need)
        except Exception as e:
            print('ERR', f, repr(e)); continue
        nsort += ok; tot += 1
        for q in r:
            inst += 1; mn = min(mn, q['conc'])
            if q['conc'] < 5: bad.append((q, ok))
            print('INSTANCE', q, 'sorter' if ok else 'NOT-sorter')
    print('SUMMARY files', tot, 'sorter', nsort, 'instances(hyp satisfied)', inst, 'min conclusion kill', mn if inst else None, 'counterexamples', len(bad))
    for b in bad[:20]: print('CE', b)
