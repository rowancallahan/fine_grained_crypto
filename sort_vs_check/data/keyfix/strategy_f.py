"""strategy f: GF(2)-span invariant.  U = span(1, inputs, all gate functions).  ker(k,c) = dim U - dim U|rho
(= dimension of {f in U : f vanishes on {key k = c}}).  Also N_lin = dim U - 1 - n*w (rank of family beyond inputs)
and the rank-loss  rl = dim(U) - dim(U|rho) - w  (the w = key-k inputs themselves, which are always in the kernel when c=0 resp. up to const).
Claim F1: max_{k,c} rl >= 4w-2.   Claim F2: N_lin == N for the families (no linear dependencies)."""
import sys, json, numpy as np
from kf import evaluate, restrict_mask, keyfix, nclasses, trivset, sort_ok
def rank(vecs):
    piv = {}
    for v in vecs:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; break
    return len(piv)
def toint(a): return int.from_bytes(np.packbits(a).tobytes(), 'big')
def run(fn):
    c = json.load(open(fn)); n, w = c['n'], c['w']; V = n * w
    cols = evaluate(c); assert sort_ok(c, cols)
    ones = np.ones_like(cols[0])
    fam = [ones] + cols
    dU = rank([toint(f) for f in fam]); Nc = nclasses(cols[V:], trivset(cols[:V]))
    res = []
    for k in range(n):
        for val in (0, (1 << w) - 1):
            sel = restrict_mask(n, w, keyfix(c, cols, k, val))
            d = rank([toint(f[sel]) for f in fam]); res.append((k, val, dU - d - w))
    best = max(r[2] for r in res)
    print(f"{fn}: n={n} w={w} N={Nc} dimU-1-V={dU-1-V} rank-loss(k,val)={res} max={best} 4w-2={4*w-2}")
for fn in sys.argv[1:]: run(fn)
