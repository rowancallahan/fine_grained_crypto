"""n-key generalisation of functional layer substitutions.  Layer j = variables {i*w+j : i<n}.  Substitution: every variable of layer j := h xor c
(h a wire or variable of the family independent of layer j), c in {0,1}; constants: h = 0.  The residual contains sort(n, w-1) (equal bits
at position j do not affect order).  Conventions A (h free extra source) / B (h an ordinary class).
usage: python3 func_n.py <family>   family in: bz_4_3_1, adv_3_2_0 ..."""
import numpy as np, json, sys, os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import kf

def bz_to_kf(path):
    d = json.load(open(path)); nx, ny, w = d['nx'], d['ny'], d['w']; n = nx
    # wires: 0 const, 1..ny = y, ny+1..ny+nx = x ; y_{i*(w-1)+j-1} = key i bit j (j>=1); x_i = key i bit 0
    m = {0: -1}
    for i in range(nx):
        m[ny + 1 + i] = i * w
        for j in range(1, w): m[1 + i * (w - 1) + j - 1] = i * w + j
    V = n * w; gates = []
    for g, (op, a, b) in enumerate(d['gates']):
        if op == 'xor': op4 = (0, 1, 1, 0)
        else:
            I, J = int(op[3]), int(op[4]); op4 = tuple(int((p ^ I) & (q ^ J)) for p in (0, 1) for q in (0, 1))
        gates.append((op4, m[a], m[b])); m[1 + ny + nx + g] = V + g
    return {'n': n, 'w': w, 'gates': gates, 'outputs': [m[o] for o in d['outputs']]}

def load(name):
    if name.startswith('bz_'): return bz_to_kf(os.path.join(HERE, '..', 'blockzero', 'sorter_%s.json' % name[3:]))
    c = json.load(open(os.path.join(HERE, name + '.json')))
    c['gates'] = [(tuple(op), a, b) for op, a, b in c['gates']]; return c

def evalrows(c):
    cols = kf.evaluate(c); return cols

class Ctx:
    def __init__(self, c):
        self.c = c; self.n = c['n']; self.w = c['w']; self.V = self.n * self.w
        self.cols = kf.evaluate(c); assert kf.sort_ok(c, self.cols)
        self.N0 = kf.nclasses(self.cols[self.V:], kf.trivset(self.cols[:self.V]))
        self.idxall = np.arange(1 << self.V, dtype=np.int64)
    def layer(self, j): return [i * self.w + j for i in range(self.n)]
    def depends(self, wire, vars_):
        t = self.cols[wire]
        return any(np.any(t != t[self.idxall ^ (1 << (self.V - 1 - v))]) for v in vars_)
    def kills(self, j, h, cflip, conv='A'):
        n, w, V = self.n, self.w, self.V
        L = set(self.layer(j)); surv = [v for v in range(V) if v not in L]; m = len(surv); R = 1 << m
        r = np.arange(R, dtype=np.int64)
        val = {v: (r >> (m - 1 - k)) & 1 for k, v in enumerate(surv)}
        def oidx(hv):
            idx = np.zeros(R, dtype=np.int64)
            for v in range(V): idx |= (val[v] if v in val else hv) << (V - 1 - v)
            return idx
        if h is None: hv = np.zeros(R, dtype=np.int64)
        else: hv = self.cols[h][oidx(np.zeros(R, dtype=np.int64))].astype(np.int64)
        idx = oidx(hv ^ cflip)
        rc = [col[idx] for col in self.cols]
        triv = kf.trivset([rc[v] for v in surv]); triv.add(kf.norm(np.zeros(R, dtype=np.uint8)))
        if conv == 'A' and h is not None: triv.add(kf.norm(rc[h]))
        N1 = kf.nclasses(rc[V:], triv)
        return self.N0 - N1, rc
    def verify(self, j, h, cf):
        n, w, V = self.n, self.w, self.V
        k, rc = self.kills(j, h, cf)
        surv = [v for v in range(V) if v not in set(self.layer(j))]; m = len(surv); R = 1 << m
        r = np.arange(R, dtype=np.int64); val = {v: (r >> (m - 1 - kk)) & 1 for kk, v in enumerate(surv)}
        keys = []
        for i in range(n):
            x = np.zeros(R, dtype=np.int64)
            for jj in range(w):
                if jj != j: x = x * 2 + val[i * w + jj]
            keys.append(x)
        keys = np.sort(np.stack(keys), axis=0); L = w - 1
        for i in range(n):
            for q, jj in enumerate([x for x in range(w) if x != j]):
                if not np.array_equal(rc[self.c['outputs'][i * w + jj]], ((keys[i] >> (L - 1 - q)) & 1)): return False
        return True
    def best(self, j, conv):
        best = (self.kills(j, None, 0, conv)[0], 'const0'); k1 = self.kills(j, None, 1, conv)[0]
        if k1 > best[0]: best = (k1, 'const1')
        constbest = best
        L = set(self.layer(j)); fb = (-1, None)
        for h in list(range(self.V)) + list(range(self.V, self.V + len(self.c['gates']))):
            if h in L or self.depends(h, self.layer(j)): continue
            for cf in (0, 1):
                k = self.kills(j, h, cf, conv)[0]
                if k > fb[0]: fb = (k, (h, cf))
        return constbest, fb

def report(name, layers=None):
    c = load(name); X = Ctx(c)
    print(f'{name}: n={X.n} w={X.w} gates={len(c["gates"])} N={X.N0}  (2n={2*X.n})', flush=True)
    for j in (layers if layers is not None else range(X.w)):
        cb, fbA = X.best(j, 'A'); _, fbB = X.best(j, 'B')
        v = X.verify(j, *fbA[1])
        # also best functional restricted to non-variable gates
        print(f'   layer {j}: const max {cb[0]} ({cb[1]}) | functional A {fbA[0]} (h={fbA[1]}, var-h<{X.V}) B {fbB[0]} | sorter-verify {v}', flush=True)

if __name__ == '__main__':
    for nm in sys.argv[1:]: report(nm)
