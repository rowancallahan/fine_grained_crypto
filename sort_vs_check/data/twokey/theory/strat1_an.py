"""strat1_an: top-layer (layer 0, all n top bits := c) death analysis for kf-format circuits {n,w,gates,outputs}.
members = first gate of each non-trivial class (up to complement) in gate order.  D_c = members whose image under Z(0,c) is trivial or equals
the image of an earlier member.  R = readers of a top literal, X = classes of the n top-bit outputs, P = members depending on tops only."""
import sys, os, json, glob
HERE = os.path.dirname(os.path.abspath(__file__))
D = os.path.join(HERE, '..', '..')
sys.path.insert(0, os.path.join(D, 'keyfix')); sys.path.insert(0, os.path.join(D, 'layermenu')); sys.path.insert(0, os.path.join(D, 'twokey'))
import numpy as np, kf

def to_kf(d):
    d = dict(d); d['gates'] = [(tuple(op), a, b) for op, a, b in d['gates']]; return d

class An:
    def __init__(self, c):
        self.c = c; n, w = c['n'], c['w']; V = n * w; self.n, self.w, self.V = n, w, V
        self.cols = kf.evaluate(c); assert kf.sort_ok(c, self.cols)
        self.tops = [i * w for i in range(n)]
        cols = self.cols; self.triv = kf.trivset(cols[:V])
        seen = {}; self.members = []; self.mwire = {}
        for gi in range(len(c['gates'])):
            k = kf.norm(cols[V + gi])
            if k in self.triv: continue
            if k in seen: self.mwire[V + gi] = seen[k]; continue
            seen[k] = len(self.members); self.mwire[V + gi] = seen[k]; self.members.append(V + gi)
        self.cls = seen; self.N = len(self.members)
        topn = {kf.norm(cols[t]) for t in self.tops}
        self.R = set(); self.readers_gate = {}
        for mi, wi in enumerate(self.members):
            op, a, b = c['gates'][wi - V]
            for x in (a, b):
                if x >= 0 and kf.norm(cols[x]) in topn: self.R.add(mi)
        self.X = {seen[kf.norm(cols[c['outputs'][i * w]])] for i in range(n)
                  if kf.norm(cols[c['outputs'][i * w]]) in seen}
        self.sel = {}
        for cc in (0, 1): self.sel[cc] = kf.restrict_mask(n, w, {t: cc for t in self.tops})
        self.img = {cc: [cols[wi][self.sel[cc]] for wi in self.members] for cc in (0, 1)}
        self.free = {cc: [cols[v][self.sel[cc]] for v in range(V) if v not in self.tops] for cc in (0, 1)}
        self.Dset = {}
        for cc in (0, 1):
            tv = kf.trivset(self.free[cc]); sn = set(); out = set()
            for mi, im in enumerate(self.img[cc]):
                k = kf.norm(im)
                if k in tv or k in sn: out.add(mi)
                sn.add(k)
            self.Dset[cc] = out
        self.P = set()
        for mi, wi in enumerate(self.members):
            t = cols[wi].reshape([2] * V)
            ok = True
            for v in range(V):
                if v in self.tops: continue
                if not np.array_equal(np.take(t, 0, axis=v), np.take(t, 1, axis=v)): ok = False; break
            if ok: self.P.add(mi)
        self.C = {cc: {mi for mi, im in enumerate(self.img[cc]) if im.min() == im.max()} for cc in (0, 1)}
    def kill(self, cc): return len(self.Dset[cc])
    def RX(self): return self.R | self.X
    def extras(self, cc): return self.Dset[cc] - self.RX()

def kind(A, wire):
    """kind of an input wire of a gate"""
    if wire < 0: return 'zero'
    if wire in A.tops: return 'TOP'
    if wire < A.V: return 'low'
    mi = A.mwire.get(wire)
    if mi is None: return 'triv'
    k = []
    for nm, S in (('X', A.X), ('R', A.R), ('P', A.P)):
        if mi in S: k.append(nm)
    for cc in (0, 1):
        if mi in A.C[cc]: k.append('C%d' % cc)
    return '+'.join(k) or 'other'

def all_families(include_big=True):
    fams = []
    import lm, func_n
    for (n, wp, size) in ((3, 2, 3), (3, 3, 3), (4, 2, 5), (4, 3, 5)):
        for net in lm.all_networks(n, size)[:2]:
            for st in ('xor', 'mux', 'pxor'):
                fams.append((f'net{n}_{wp}_{st}', lm.network_circuit(n, wp, net, st)))
        fams.append((f'rank{n}_{wp}', lm.rank_circuit(n, wp)))
    for f in sorted(glob.glob(D + '/layermenu/best_*.json')) + sorted(glob.glob(D + '/cell33/circuits/*.json')) + sorted(glob.glob(D + '/keyfix/adv_*.json')) + sorted(glob.glob(D + '/keyfix/gen_*.json')):
        try: fams.append((os.path.basename(f), to_kf(json.load(open(f)))))
        except Exception as e: pass
    for f in sorted(glob.glob(os.environ.get('K8FAMS','/tmp/claude-0/s/485910380405/scratchpad/k8fams') + '/*.json')):
        try: fams.append(('k8_' + os.path.basename(f), to_kf(json.load(open(f)))))
        except Exception as e: pass
    for f in sorted(glob.glob(D + '/layermenu/bzfam/sorter_*.json')) + [D + '/blockzero/sorter_4_3_1.json']:
        fams.append(('bz_' + os.path.basename(f), func_n.bz_to_kf(f)))
    return fams
if __name__ == '__main__':
    for lab, c in all_families():
        try: A = An(c)
        except Exception as e: print('skip', lab, repr(e)[:60]); continue
        E0, E1 = len(A.extras(0)), len(A.extras(1))
        print(f"{lab:36s} n={A.n} w={A.w} N={A.N} |R|={len(A.R)} |X|={len(A.X)} |RX|={len(A.RX())} k0={A.kill(0)} k1={A.kill(1)} E0={E0} E1={E1} sum-n={E0+E1-A.n} |P\\RX|={len(A.P-A.RX())} RX<=D={A.RX()<=A.Dset[0] and A.RX()<=A.Dset[1]}", flush=True)
