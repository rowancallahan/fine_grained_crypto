"""Shared analysis for cell (3,3) lemma L7.  Family = kf circuit {n,w(=wp),gates,outputs}; classes = non-trivial gate functions up to complement.
Layer j = variables {i*wp+j}; j=0 is the MSB ('top') layer.  All quantities refer to Z(j,c): layer j := c.
usage: import c33; F = c33.Fam(circuit_dict); F.layer(j,c) -> dict"""
import sys, os, json, glob
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
LM = os.path.join(HERE, '..', 'layermenu'); KF = os.path.join(HERE, '..', 'keyfix')
sys.path.insert(0, LM); sys.path.insert(0, KF)
import kf, lm

def load(path):
    c = json.load(open(path))
    if not isinstance(c, dict) or 'gates' not in c or 'n' not in c: return None
    c['gates'] = [(tuple(op), a, b) for op, a, b in c['gates']]
    return c

def nrm(a): return np.packbits(a ^ a[0]).tobytes()

class Fam:
    def __init__(self, c):
        self.c = c; n, wp = c['n'], c['w']; self.n, self.wp = n, wp; V = self.V = n * wp
        self.cols = kf.evaluate(c); self.R = 1 << V
        self.is_sorter = bool(c['outputs']) and kf.sort_ok(c, self.cols)
        cols = self.cols
        self.triv = {nrm(np.zeros(self.R, np.uint8))} | {nrm(np.array(cols[v], np.uint8)) for v in range(V)}
        self.key = {}; self.cls = []          # class id -> key ; list of gate indices
        self.gcls = {}                         # wire -> class id (nontrivial)
        self.members = []                      # class id -> list of gate wire ids
        k2i = {}
        for t in range(len(c['gates'])):
            w = V + t; k = nrm(np.array(cols[w], np.uint8))
            if k in self.triv: continue
            if k not in k2i: k2i[k] = len(self.members); self.members.append([])
            self.members[k2i[k]].append(w); self.gcls[w] = k2i[k]
        self.N = len(self.members)
        self.k2i = k2i
        self.fn = [np.array(cols[m[0]], np.uint8) for m in self.members]   # representative function
        # outputs
        self.out = {}   # class id -> list of (key, bit)
        if self.is_sorter:
            for pos, wr in enumerate(c['outputs']):
                if wr >= V and wr in self.gcls: self.out.setdefault(self.gcls[wr], []).append((pos // wp, pos % wp))
        # dependence on each variable
        self.dep = []
        for f in self.fn:
            d = set()
            for v in range(V):
                if (f != f[np.arange(self.R) ^ (1 << (V - 1 - v))]).any(): d.add(v)
            self.dep.append(d)
        # direct readers.  alias[w] = variable v if wire w computes the literal +-x_v (trivial gates are free wires in an SL family)
        self.alias = {v: v for v in range(V)}
        vk = {nrm(np.array(cols[v], np.uint8)): v for v in range(V)}
        self.n_alias_gates = 0
        for t in range(len(c['gates'])):
            w = V + t; k = nrm(np.array(cols[w], np.uint8))
            if k in vk: self.alias[w] = vk[k]; self.n_alias_gates += 1
        self.reads = [set() for _ in range(self.N)]       # class -> set of variables read directly (atom or literal-alias wire) by some member gate
        self.reads_atom = [set() for _ in range(self.N)]  # only literal atoms (gate-level, ignoring aliases)
        self.first_gate = [m[0] for m in self.members]
        for ci, m in enumerate(self.members):
            for w in m:
                _, a, b = c['gates'][w - V]
                for x in (a, b):
                    if 0 <= x < V: self.reads_atom[ci].add(x)
                    if x in self.alias: self.reads[ci].add(self.alias[x])
        self.ctx = {}
    def lay(self, j): return {i * self.wp + j for i in range(self.n)}
    def item_img(self, j, cc):
        key = (j, cc)
        if key not in self.ctx:
            rho = {v: ('c', cc) for v in self.lay(j)}
            idx, surv = lm.residual_idx(self.V, rho)
            X = kf.inputs(self.n, self.wp)
            trv = {np.packbits(np.zeros(len(idx), np.uint8)).tobytes()}
            for v in range(self.V):
                trv.add(nrm(np.array(X[v][idx], np.uint8)))
            self.ctx[key] = (idx, trv)
        return self.ctx[key]
    def layer(self, j, cc):
        idx, trv = self.item_img(j, cc)
        T = self.lay(j)
        img = {}; C = set(); Lc = set(); imgk = []
        for ci in range(self.N):
            b = self.fn[ci][idx]; k = nrm(b); imgk.append(k)
            img.setdefault(k, []).append(ci)
            if not b.any() or b.all(): C.add(ci)
        survivors = {k for k in img if k not in trv}
        kill = self.N - len(survivors)
        Rr = {ci for ci in range(self.N) if self.reads[ci] & T}
        O = {ci for ci, l in self.out.items() if any(b == j for _, b in l)}
        P = {ci for ci in range(self.N) if self.dep[ci] and self.dep[ci] <= T}
        # first reader (gate order) = class of the smallest wire id among readers
        order = sorted(range(self.N), key=lambda ci: self.first_gate[ci])
        g1 = next((ci for ci in order if self.dep[ci] & T), None)
        first_readers = {}
        for v in sorted(T):
            first_readers[v] = next((ci for ci in order if v in self.reads[ci]), None)
        # classes dying by trivial image vs collision
        dead_triv = {ci for ci in range(self.N) if imgk[ci] in trv}
        coll = 0
        for k, cl in img.items():
            if k not in trv and len(cl) > 1: coll += len(cl) - 1
        return dict(j=j, c=cc, N=self.N, kill=kill, R=Rr, O=O, C=C, P=P, g1=g1, fr=first_readers,
                    dead_triv=dead_triv, coll=coll, img=imgk, trv=trv)

def fam_files():
    base = os.path.join(HERE, '..')
    fs = []
    for f in sorted(glob.glob(os.path.join(base, '**', '*.json'), recursive=True)):
        rel = os.path.relpath(f, base)
        if rel.startswith('cell33'): continue
        try: c = json.load(open(f))
        except Exception: continue
        if isinstance(c, dict) and 'gates' in c and c.get('n') == 3 and c.get('w') in (2, 3):
            fs.append(f)
    return fs

# ---------------------------------------------------------------- generic restriction rho = {var: bit}
def kill_rho(F, rho):
    """number of classes lost under the constant restriction rho (dict var->bit); also returns the set of dying classes in a canonical
    form: classes whose image is trivial or equal to the image of an EARLIER class (order = first gate)."""
    r = {v: ('c', b) for v, b in rho.items()}
    idx, surv = lm.residual_idx(F.V, r)
    X = kf.inputs(F.n, F.wp)
    trv = {np.packbits(np.zeros(len(idx), np.uint8)).tobytes()}
    for v in range(F.V): trv.add(nrm(np.array(X[v][idx], np.uint8)))
    order = sorted(range(F.N), key=lambda ci: F.first_gate[ci])
    seen = set(); dead = set(); imgs = {}
    for ci in order:
        k = nrm(F.fn[ci][idx]); imgs[ci] = k
        if k in trv or k in seen: dead.add(ci)
        else: seen.add(k)
    return len(dead), dead, imgs

def top_vars(F): return sorted(F.lay(0))

def reader_classes(F, v):
    return {ci for ci in range(F.N) if v in F.reads[ci]}

def first_reader(F, v):
    rs = reader_classes(F, v)
    return min(rs, key=lambda ci: F.first_gate[ci]) if rs else None

def gate_type(F, ci):
    """type of the first gate of class ci: 'xor' (xor/xnor), 'and' (AND/OR type = 1 or 3 ones), 'lit' otherwise"""
    op = F.c['gates'][F.first_gate[ci] - F.V][0]; s = sum(op)
    return 'xor' if s == 2 and op[0] == op[3] and op[1] == op[2] and op[0] != op[1] else ('and' if s in (1, 3) else 'other')
