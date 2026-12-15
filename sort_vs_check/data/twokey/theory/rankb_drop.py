"""rankb_drop: D-drop (dim ker pi - n) of W = span(1,in,outputs) + span(F) under Z(j,c), for F = all pairwise prefix compares G and prefix equalities E (hypothetical 'forced' set)
and F_adj = only adjacent-rank pairs on sorted outputs' inputs for n=2.  Compare with n-1 (outputs only) and 4n-6."""
import sys, os, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import phi_lib as P
from rankb_test import cands, basis_of

def sorter_out(n, w):
    V = n * w; idx = np.arange(1 << V, dtype=np.int64)
    keys = np.stack([(idx >> ((n - 1 - i) * w)) & ((1 << w) - 1) for i in range(n)]); keys.sort(axis=0)
    return [((keys[i] >> (w - 1 - j)) & 1).astype(np.uint8) for i in range(n) for j in range(w)]

def restr(f, n, w, j, c):
    V = n * w; idx = np.arange(1 << V, dtype=np.int64)
    sel = np.ones(1 << V, bool)
    for i in range(n): sel &= (((idx >> (V - 1 - (i * w + j))) & 1) == c)
    return f[sel]

def dim(vecs): return len(basis_of(vecs))

def drop(fs, n, w, j, c):
    V = n * w; ai = P.asint
    inp = []; idx = np.arange(1 << V, dtype=np.int64)
    for v in range(V): inp.append(((idx >> (V - 1 - v)) & 1).astype(np.uint8))
    one = np.ones(1 << V, np.uint8)
    U = [one] + inp + fs
    dU = dim([ai(x) for x in U])
    R = [restr(x, n, w, j, c) for x in U]
    dR = dim([ai(x) for x in R])
    return dU - dR - n

if __name__ == '__main__':
    for n, w in ((2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (4, 2)):
        outs = sorter_out(n, w); cd = cands(n, w)
        G = [v for k, v in cd.items() if k[0] == 'G']; E = [v for k, v in cd.items() if k[0] == 'E']
        # n=2 only pair: F2 = prefix G both directions
        res = {}
        for name, fs in (('out', outs), ('out+G', outs + G), ('out+G+E', outs + G + E)):
            res[name] = [max(drop(fs, n, w, j, c) for c in (0, 1)) for j in range(w)]
        print((n, w), 'n-1=%d 4n-6=%d' % (n - 1, 4 * n - 6), res, flush=True)
