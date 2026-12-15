"""Independent re-implementation (written from the Lean source, does not import thinmask.py / kf.py) of the
hypotheses of ThinMaskedOpen3 (Cell33Eight.lean) and of N, SL, IsSort, KSet, Mask.Masked, Mask.TwoKill.
Truth tables: numpy bool arrays of length 2^V indexed by the input vector z, z_v = (idx >> v) & 1 (variable v = bit v;
deliberately the opposite bit order to kf.py).  Variable pos i j = i*w + j (j = 0 is the top bit, MSB).
usage: python3 h3check_impl2.py circuit.json [--all]   (--all: also list every admissible (g,t,t') and its status)"""
import sys, json, itertools
import numpy as np

class Fam:
    def __init__(self, path):
        c = json.load(open(path)); self.n, self.w = c['n'], c['w']; V = self.V = self.n * self.w
        self.R = 1 << V; idx = self.idx = np.arange(self.R)
        self.X = [((idx >> v) & 1).astype(bool) for v in range(V)]
        self.c0 = np.zeros(self.R, bool); self.c1 = np.ones(self.R, bool)
        wires = list(self.X); self.gates = c['gates']; self.src = []
        for k, (op, a, b) in enumerate(self.gates):
            u = self.c0 if a == -1 else wires[a]; v = self.c0 if b == -1 else wires[b]
            tab = np.array(op, bool)[2 * u.astype(int) + v.astype(int)]   # op indexed (a,b) -> op[2a+b]
            wires.append(tab); self.src.append((op, a, b))
        self.tabs = wires[V:]; self.outputs = c['outputs']
        self.triv = {self.c0.tobytes(), self.c1.tobytes()}
        for x in self.X: self.triv |= {x.tobytes(), (~x).tobytes()}
    # ---- Lean-level notions on tables
    def Triv(self, f): return f.tobytes() in self.triv
    def norm(self, f): return (~f) if f[0] else f          # f(0..0) is index 0
    def nk(self, f): return self.norm(f).tobytes()
    def upd(self, f, t, c):                                 # precomp (upd t c) f
        j = self.idx & ~(1 << t); j = j | ((1 << t) if c else 0); return f[j]
    def indep(self, f, t): return bool((f == f[self.idx ^ (1 << t)]).all())
    def sym2(self, f, x, y):
        d = ((self.idx >> x) ^ (self.idx >> y)) & 1; perm = self.idx ^ (d << x) ^ (d << y); return bool((f == f[perm]).all())
    def image(self, S, t, c):
        d = {}
        for f in S: g = self.upd(f, t, c); d[g.tobytes()] = g
        return list(d.values())
    def N(self, S): return len({self.nk(f) for f in S if not self.Triv(f)})
    # ---- checks
    def check_SL(self):
        """each gate's table = op(wire tables) with wires atoms (const, positive projection) or members inserted EARLIER (by table)."""
        seen = set(); atoms = {self.c0.tobytes(), self.c1.tobytes()} | {x.tobytes() for x in self.X}
        for k, (op, a, b) in enumerate(self.src):
            for w in (a, b):
                if w == -1 or w < self.V: continue
                if w - self.V >= k: return False, f'gate {k} reads later gate {w-self.V}'
            ok = True
            for w in (a, b):
                tb = self.c0 if w == -1 else (self.X[w] if w < self.V else self.tabs[w - self.V])
                if tb.tobytes() not in atoms and tb.tobytes() not in seen: ok = False
            if not ok: return False, f'gate {k} has a wire not in atoms/earlier set'
            seen.add(self.tabs[k].tobytes())
        return True, f'{len(seen)} distinct members of {len(self.tabs)} gates'
    def check_sort(self):
        n, w = self.n, self.w
        for z in range(self.R):
            bit = [(z >> v) & 1 for v in range(self.V)]
            ink = [sum(bit[i * w + j] << (w - 1 - j) for j in range(w)) for i in range(n)]    # val: bit 0 = MSB
            out = [int(self.tabs[o - self.V][z]) if o >= self.V else bit[o] for o in self.outputs]
            outk = [sum(out[i * w + j] << (w - 1 - j) for j in range(w)) for i in range(n)]
            if outk != sorted(ink): return False
        return True

def kill_table(F):
    S = F.tabs; N0 = F.N(S); r = {}
    for i in range(F.n):
        for c in (0, 1): r[(i, c)] = N0 - F.N(F.image(S, i * F.w, c))
    return N0, r

def masked(F, S3, tp, cval=0):
    """Mask.Masked tp cval S3, verbatim."""
    nt = [f for f in S3 if not F.Triv(f)]
    fl = F.idx ^ (1 << tp); z0 = F.upd  # noqa
    low = F.idx[(F.idx >> tp) & 1 == 0]; hi = low | (1 << tp)
    dep = [not F.indep(f, tp) for f in nt]
    wires = [F.c0, F.c1] + [x for k, x in enumerate(F.X) if k != tp] + list(S3)
    ind_wires = [h for h in wires if F.indep(h, tp)]
    cands = []
    for gi, g in enumerate(nt):
        if not dep[gi]: continue
        # exists op, wire h indep of tp, g = op(z_tp, h z)
        ok = False
        for h in ind_wires:
            for op in itertools.product((0, 1), repeat=4):
                val = np.array(op, bool)[2 * ((F.idx >> tp) & 1) + h.astype(int)]
                if (val == g).all(): ok = True; break
            if ok: break
        if not ok: continue
        # Thru: f z determined by (g z, z with tp:=0)
        thru = all(((f[low] == f[hi]) | (g[low] != g[hi])).all() for f in nt)
        if not thru: continue
        ng = F.nk(g)
        d1 = all(F.nk(f) == ng for f, df in zip(nt, dep) if df)
        gc = F.upd(g, tp, cval); d2 = not (gc.all() or (~gc).all())
        if d1 or d2: return True
    return False

def twokill(F, S3, tp, cval=0):
    cls = {}
    for f in S3:
        if not F.Triv(f): cls.setdefault(F.nk(f), f)
    keys = list(cls); img = {}
    for k in keys:
        im = F.upd(cls[k], tp, cval); img[k] = None if F.Triv(im) else F.nk(im)
    grp = {}
    for k in keys:
        if img[k] is not None: grp.setdefault(img[k], set()).add(k)
    ok1 = lambda k, a1, a2: img[k] is None or len(grp[img[k]] - {a1, a2}) >= 1
    # ordered pair search over classes that can possibly collapse
    cand = [k for k in keys if img[k] is None or len(grp[img[k]]) >= 2]
    for a1, a2 in itertools.combinations(cand, 2):
        if ok1(a1, a1, a2) and ok1(a2, a1, a2): return True
    return False

def analyse(F, i, a, b, listall=False):
    """c = 0 (top_i := 0). returns list of dicts, one per admissible (g,t,t') (hyps of ThinMaskedOpen3 except Masked/TwoKill flagged)."""
    w = F.w; ti, ta, tb = i * w, a * w, b * w
    S2 = F.image(F.tabs, ti, 0); N2 = F.N(S2)
    twoV = {}
    for f in S2:
        if F.Triv(f): continue
        # f function of (x,y) alone
        if all(F.indep(f, v) for v in range(F.V) if v not in (ta, tb)): twoV[F.nk(f)] = f
    symnt = {}
    for h in S2:
        if not F.Triv(h) and F.sym2(h, ta, tb): symnt[F.nk(h)] = h
    concl = N2 - F.N(F.image(F.image(S2, ta, 0), tb, 0))
    res = []; mcache = {}
    for g in S2:
        if F.Triv(g) or F.sym2(g, ta, tb): continue
        K = set(twoV) | {F.nk(g)}
        for t, tp in ((ta, tb), (tb, ta)):
            hgc = True
            for c in (0, 1):
                gc = F.upd(g, t, c)
                if F.Triv(gc): continue
                if not any(F.nk(F.upd(h, t, c)) == F.nk(gc) for h in symnt.values()): hgc = False
            if not hgc: continue
            if t not in mcache:
                S3 = F.image(S2, t, 0)
                M = masked(F, S3, tp, 0); T = twokill(F, S3, tp, 0) if M or listall else None
                mcache[t] = (M, T, N2 - F.N(S3))
            M, T, k1 = mcache[t]
            res.append(dict(i=i, a=a, b=b, t=t, tp=tp, K=len(K), masked=M, twokill=T, k1=k1, concl=concl,
                            hyp=(len(K) == 3 and M), adapt_ok=(len(K) >= 4 or (not M) or bool(T)), N2=N2))
    return res

if __name__ == '__main__':
    F = Fam(sys.argv[1]); print('gates', len(F.tabs), 'V', F.V)
    print('SL:', F.check_SL()); print('IsSort:', F.check_sort())
    outs = [F.tabs[o - F.V] if o >= F.V else F.X[o] for o in F.outputs]
    print('outputs are wires of S:', all(o >= F.V or o >= 0 for o in F.outputs))
    N0, kt = kill_table(F); print('N(S) =', N0, ' single-top kills (i,c):', kt)
    for i in range(F.n):
        if kt[(i, 0)] < 3: continue
        a, b = [x for x in range(F.n) if x != i]
        S2 = F.image(F.tabs, i * F.w, 0)
        for (aa, bb) in ((a, b), (b, a)):
            r = analyse(F, i, aa, bb, listall='--all' in sys.argv)
            hyp = [q for q in r if q['hyp']]
            print(f'i={i} (a,b)=({aa},{bb}): N(S2)={F.N(S2)}, admissible(g,t)={len(r)}, '
                  f'with |K|=3&Masked={len(hyp)}; hyp&conclusion-failing={sum(1 for q in hyp if q["concl"]<5)}; '
                  f'conclusion kills={sorted({q["concl"] for q in r})}')
            if hyp:
                print('   hyp instances: twokill flags', sorted({(q['t'], q['twokill']) for q in hyp}), 'k1', {q['k1'] for q in hyp})
            if '--all' in sys.argv:
                print('   adapt_ok per (g,t,t\'):', sum(q['adapt_ok'] for q in r), '/', len(r), ' (ThinMaskedAdapt needs >=1)')
