"""strat1_lib: class counting for blockzero-format families (wire 0 = const 0, wires 1..ny lows y, ny+1..ny+nx tops x, then gates).
Restriction Q_c: all tops := c.  Members = gates with non-trivial, pairwise distinct (up to complement) functions, in gate order."""
import json, itertools, numpy as np

def load(path):
    d = json.load(open(path)); return d
def tables(d):
    nx, ny = d['nx'], d['ny']; V = nx + ny
    idx = np.arange(1 << V)
    # row index bit (V-1-i) = coordinate i of product order (y_1..y_ny, x_1..x_nx)
    cols = [np.zeros(1 << V, dtype=np.uint8)] + [((idx >> (V - 1 - i)) & 1).astype(np.uint8) for i in range(V)]
    ops = []
    for op, a, b in d['gates']:
        A, B = cols[a], cols[b]
        if op == 'xor': cols.append(A ^ B)
        else:
            i, j = int(op[3]), int(op[4]); cols.append((A ^ i) & (B ^ j))
    return cols
def norm_t(t):
    t = np.asarray(t, dtype=np.uint8)
    return (1 - t if t[0] else t).tobytes()

class Fam:
    def __init__(self, d):
        self.d = d; self.nx, self.ny = d['nx'], d['ny']; self.V = self.nx + self.ny
        self.cols = tables(d); self.gates = d['gates']
        V = self.V; self.base = 1 + V
        idx = np.arange(1 << V)
        self.Q = {}
        tm = (1 << self.nx) - 1
        self.Q[0] = np.nonzero((idx & tm) == 0)[0]
        self.Q[1] = np.nonzero((idx & tm) == tm)[0]
        triv = {norm_t(c) for c in self.cols[:self.base]}
        self.triv = triv
        # members: first gate index for each non-trivial class
        self.members = []; seen = {}
        self.cls_of_gate = {}
        for gi in range(len(self.gates)):
            k = norm_t(self.cols[self.base + gi])
            if k in triv: continue
            if k in seen: self.cls_of_gate[gi] = seen[k]; continue
            seen[k] = len(self.members); self.cls_of_gate[gi] = seen[k]; self.members.append(gi)
        self.N = len(self.members)
        self.wire_member = {}  # wire -> member index or None (literal/trivial)
        for gi in range(len(self.gates)):
            k = norm_t(self.cols[self.base + gi]); self.wire_member[self.base + gi] = seen.get(k)
        self.tops = [self.ny + 1 + i for i in range(self.nx)]
        self.img = {}
        for c in (0, 1):
            self.img[c] = [self.cols[self.base + gi][self.Q[c]] for gi in self.members]
    def lit_images(self, c):
        s = {norm_t(np.zeros(len(self.Q[c]), dtype=np.uint8))}
        for w in range(1, 1 + self.ny):
            s.add(norm_t(self.cols[w][self.Q[c]]))
        return s
    def dead(self, c):
        """returns list of booleans per member: dies (trivial image or equals image of an earlier member)"""
        lit = self.lit_images(c); seen = set(); out = []
        for im in self.img[c]:
            k = norm_t(im)
            if k in lit or k in seen: out.append(True)
            else: out.append(False)
            seen.add(k)   # note: trivial ones too (harmless)
        return out
    def readers(self):
        R = set()
        for mi, gi in enumerate(self.members):
            op, a, b = self.gates[gi]
            for x in (a, b):
                if x in self.tops: R.add(mi)
        return R
    def thresholds(self):
        """members equal (up to complement) to thr_k of the tops, k=1..nx"""
        idx = np.arange(1 << self.V); xs = idx & ((1 << self.nx) - 1)
        pc = np.array([bin(i).count('1') for i in range(1 << self.nx)])[xs]
        out = {}
        for k in range(1, self.nx + 1):
            key = norm_t((pc >= k).astype(np.uint8))
            for mi, gi in enumerate(self.members):
                if norm_t(self.cols[self.base + gi]) == key: out[k] = mi
        return out
    def pure_top(self):
        """members depending on tops only"""
        P = set(); V = self.V
        for mi, gi in enumerate(self.members):
            t = self.cols[self.base + gi].reshape([2] * V)  # axes: y_1..y_ny, x_1..x_nx
            ok = True
            for ax in range(self.ny):
                if not np.array_equal(np.take(t, 0, axis=ax), np.take(t, 1, axis=ax)): ok = False; break
            if ok: P.add(mi)
        return P
