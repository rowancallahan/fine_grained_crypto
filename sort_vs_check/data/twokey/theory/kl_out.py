"""kl_out: function-level D-drop of the sorter OUTPUT SET alone (circuit independent).
D_out = rank(outputs mod span(1,inputs)); after Z(j,c): rank of restricted outputs mod span(1, remaining inputs).
drop_out(j,c) = D_out - D_out(after) <= D-drop of every family containing the outputs (kernel of restriction on a subspace)."""
import sys, numpy as np
from phi_lib import gf2_rank, asint

def tables(n, w):
    V = n*w; idx = np.arange(1 << V, dtype=np.int64)
    keys = np.stack([(idx >> ((n-1-i)*w)) & ((1 << w)-1) for i in range(n)]); keys.sort(axis=0)
    ins = [((idx >> (V-1-v)) & 1).astype(np.uint8) for v in range(V)]
    outs = [((keys[i] >> (w-1-j)) & 1).astype(np.uint8) for i in range(n) for j in range(w)]
    return idx, ins, outs

def rank_mod(tabs, m):
    # rank of tabs mod span(1, inputs of the cube) ; inputs of a cube with m free vars handled by caller
    return gf2_rank([asint(t) for t in tabs])

def drops(n, w):
    V = n*w; idx, ins, outs = tables(n, w)
    ones = np.ones(1 << V, dtype=np.uint8)
    base = gf2_rank([asint(ones)] + [asint(t) for t in ins])      # = V+1
    D = gf2_rank([asint(ones)] + [asint(t) for t in ins] + [asint(t) for t in outs]) - base
    res = {}
    for j in range(w):
        for c in (0, 1):
            sel = np.ones(1 << V, dtype=bool)
            for i in range(n): sel &= (ins[i*w+j] == c)
            free = [ins[v][sel] for v in range(V) if v % w != j]
            o2 = [t[sel] for t in outs]
            m1 = np.ones(sel.sum(), dtype=np.uint8)
            b2 = gf2_rank([asint(m1)] + [asint(t) for t in free])
            D2 = gf2_rank([asint(m1)] + [asint(t) for t in free] + [asint(t) for t in o2]) - b2
            res[(j, c)] = D - D2
    return D, res

if __name__ == '__main__':
    ns = range(2, 6); 
    for n in ns:
        for w in range(2, 6):
            if n*w > 20: continue
            D, r = drops(n, w); best = max(r, key=lambda k: r[k])
            print(f"n={n} w={w} D_out={D} best(j,c)={best} drop_out={r[best]} 4n-6={4*n-6} all={ {k: r[k] for k in r} }", flush=True)
