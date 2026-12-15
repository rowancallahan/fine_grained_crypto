"""ranka_lib: averaging over (j,c) for rl.  U = span(1, inputs, all gate classes).  D = dim U - 1 - V.
rl(j,c) = dim ker(pi|U) - n = D(S) - D(S|Z(j,c)).  Joint kernels: dim of {f in U : f=0 on union of Z's} = dimU - rank(concatenated restrictions)."""
import sys, os, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import phi_lib as P

def vec(t): return P.asint(t)

def setup(c):
    n, w = c['n'], c['w']; V = n * w
    cols, m, free = P.evaluate(c)
    ones = np.ones(1 << V, dtype=np.uint8)
    allv = [ones] + [cols[v] for v in range(V)] + [cols[g] for g in range(V, len(cols))]
    return cols, allv

def zmask(c, js_cs):
    """boolean mask over the full cube of the union of Z(j,c) for (j,c) in js_cs"""
    n, w = c['n'], c['w']; V = n * w
    idx = np.arange(1 << V, dtype=np.int64)
    sel = np.zeros(1 << V, dtype=bool)
    for j, cc in js_cs:
        s = np.ones(1 << V, dtype=bool)
        for i in range(n): s &= (((idx >> (V - 1 - (i * w + j))) & 1) == cc)
        sel |= s
    return sel

def rank_restr(allv, sel):
    return P.gf2_rank([vec(t[sel]) for t in allv])

def analyse(c, joint=False):
    n, w = c['n'], c['w']; V = n * w
    cols, allv = setup(c)
    dimU = P.gf2_rank([vec(t) for t in allv]); D = dimU - 1 - V
    rl = {}
    for j in range(w):
        for cc in (0, 1):
            sel = zmask(c, [(j, cc)])
            rl[(j, cc)] = dimU - rank_restr(allv, sel) - n
    out = dict(n=n, w=w, V=V, dimU=dimU, D=D, rl=[[rl[(j, 0)], rl[(j, 1)]] for j in range(w)])
    if joint:
        # both c at same layer; all layers c=0 ; all layers c=1 ; all (j,c)
        K = {}
        for j in range(w):
            K[('both', j)] = dimU - rank_restr(allv, zmask(c, [(j, 0), (j, 1)])) - 2 * n   # dim ker(K0 cap K1) minus 2n
        K['all0'] = dimU - rank_restr(allv, zmask(c, [(j, 0) for j in range(w)]))
        K['all1'] = dimU - rank_restr(allv, zmask(c, [(j, 1) for j in range(w)]))
        K['all'] = dimU - rank_restr(allv, zmask(c, [(j, cc) for j in range(w) for cc in (0, 1)]))
        out['joint'] = {str(k): v for k, v in K.items()}
    return out

if __name__ == '__main__':
    import phi_run
    res = []
    maxV = int(os.environ.get('MAXV', 12))
    for name, d in phi_run.fams(maxV):
        try:
            c = P.norm_circ(d) if not isinstance(d['gates'][0][2], tuple) else d
            if not P.sort_ok(c): continue
            r = analyse(c, joint=True); r['name'] = name; res.append(r)
        except Exception as e: print('ERR', name, repr(e), flush=True)
    json.dump(res, open(os.environ.get('RANKA_JSON', '/tmp/ranka.json'), 'w'))
    print(len(res), 'circuits')
