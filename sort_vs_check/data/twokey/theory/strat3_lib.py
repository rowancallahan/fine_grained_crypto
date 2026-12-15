"""strat3: sequential peel of an n-key family (kf circuit format) with per-step kill, reader/const lower bound |R u C|, and kind of deaths.
Tables are kept on the FULL cube (restricted table = table[idx], independent of fixed layers)."""
import sys, os, json, itertools, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
D = os.path.join(HERE, '..', '..')
sys.path.insert(0, os.path.join(D, 'keyfix')); sys.path.insert(0, os.path.join(D, 'layermenu')); sys.path.insert(0, os.path.join(D, 'twokey'))
import kf

def norm_row(t): return (t ^ 1).tobytes() if t[0] else t.tobytes()

class Fam:
    def __init__(self, c, check=True):
        self.c = c; self.n = c['n']; self.w = c['w']; self.V = self.n * self.w
        self.cols = kf.evaluate(c)
        if check and c.get('outputs'): assert kf.sort_ok(c, self.cols), 'not a sorter'
        self.R = 1 << self.V; self.r = np.arange(self.R, dtype=np.int64)
        self.G = [np.asarray(x) for x in self.cols[self.V:]]
        self.outs = c.get('outputs') or []
    def layer(self, j): return [i * self.w + j for i in range(self.n)]
    def zidx(self, layers, cs):
        m = 0; val = 0
        for j, cc in zip(layers, cs):
            for v in self.layer(j):
                m |= 1 << (self.V - 1 - v)
                if cc: val |= 1 << (self.V - 1 - v)
        return (self.r & ~m) | val
    def triv(self, fixed_layers):
        """trivial set in F restricted on fixed layers: const + literals of the free variables"""
        fx = {v for j in fixed_layers for v in self.layer(j)}
        s = {norm_row(np.zeros(self.R, np.uint8))}
        for v in range(self.V):
            if v not in fx: s.add(norm_row(self.cols[v]))
        return s
    def tables_after(self, sched):
        """sched: list of (j,c) applied in order; returns tables over full cube"""
        T = self.G
        for (j, cc) in sched:
            ix = self.zidx([j], [cc]); T = [t[ix] for t in T]
        return T
    def N(self, T, fixed_layers):
        tr = self.triv(fixed_layers); return len({norm_row(t) for t in T} - tr)

def peel_profile(F, sched):
    """returns list of dicts per step: kill, RC (|R u C| lemma bound), N before"""
    T = F.G; fixed = []; out = []
    for (j, cc) in sched:
        tr = F.triv(fixed); keys = [norm_row(t) for t in T]
        cls = {}
        for t, k in enumerate(keys):
            if k in tr: continue
            cls.setdefault(k, []).append(t)
        N0 = len(cls)
        ix = F.zidx([j], [cc]); T2 = [t[ix] for t in T]
        tr2 = F.triv(fixed + [j])
        imgs = {}
        Cset = set(); Rset = set(); lit = set(); merge = set()
        seen = {}
        lay = set(F.layer(j))
        for k, ts in cls.items():
            im = norm_row(T[ts[0]][ix])
            if im == norm_row(np.zeros(F.R, np.uint8)): Cset.add(k)
            elif im in tr2: lit.add(k)
            elif im in seen: merge.add(k)
            else: seen[im] = k
            for t in ts:
                a, b = F.c['gates'][t][1:]
                if (a in lay) or (b in lay): Rset.add(k)
        N1 = len({norm_row(t) for t in T2} - tr2)
        out.append(dict(j=j, c=cc, N0=N0, kill=N0 - N1, R=len(Rset), C=len(Cset), RC=len(Rset | Cset), lit=len(lit - Rset - Cset), merge=len(merge - Rset - Cset - lit)))
        T = T2; fixed = fixed + [j]
    return out

def fam_circuits():
    import lm, func_n
    fams = {}
    for nm in ('3_3_1', '3_3_2', '4_3_1'):
        p = os.path.join(D, 'blockzero', 'sorter_%s.json' % nm)
        if os.path.exists(p): fams['bz_' + nm] = func_n.bz_to_kf(p)
    for f in ('adv_3_2_0', 'adv_3_3_0', 'adv_4_2_0'):
        c = json.load(open(os.path.join(D, 'twokey', f + '.json'))); c['gates'] = [(tuple(o), a, b) for o, a, b in c['gates']]; fams[f] = c
    for (n, wp, size) in ((3, 2, 3), (3, 3, 3), (4, 2, 5)):
        net = lm.all_networks(n, size)[0]
        for st in ('xor', 'mux', 'pxor'):
            try: fams[f'net{n}_{wp}_{st}'] = lm.network_circuit(n, wp, net, st)
            except Exception as e: pass
        fams[f'rank{n}_{wp}'] = lm.rank_circuit(n, wp)
    return fams
