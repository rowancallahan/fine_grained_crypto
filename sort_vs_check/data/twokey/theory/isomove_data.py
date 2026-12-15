"""isomove: per family (n>=3, nw<=12), per key k, side 0: #A, #B (iota, low bits free), B' (iota', low bits := 0),
min #direct readers (class reps) of key-k low bits. A = non-dup nontrivial iota-image depending on a low bit of k;
B = trivial or duplicate iota-image (Fam.D)."""
import sys, glob, os
from strat5_lib import *
def analyse(F, k, side=0):
    n, w, V = F.n, F.w, F.V
    f = {i * w: (side if i == k else 1 - side) for i in range(n)}
    sel = kf.restrict_mask(n, w, f); idx = np.nonzero(sel)[0]
    low = [k * w + j for j in range(1, w)]
    flip = {v: idx ^ (1 << (V - 1 - v)) for v in low}
    B = F.D(f); A = 0
    for r in F.reps:
        if r in B: continue
        col = F.cols[r]
        if any(not np.array_equal(col[idx], col[flip[v]]) for v in low): A += 1
    f2 = dict(f); f2.update({v: 0 for v in low}); Bp = len(F.D(f2))
    rd = [sum(1 for r in F.reps if v in F.gate[r][1:]) for v in low]
    return A, len(B), Bp, min(rd) if rd else None, rd
def load_any(p):
    return load_bz(p) if ('blockzero' in p or 'bzfam' in p) else load(p)
if __name__ == '__main__':
    fams = families()
    base = os.path.join(HERE, '..', '..')
    for p in sorted(glob.glob(base + '/blockzero/**/*sorter*.json', recursive=True))[:12]:
        try:
            c = load_bz(p)
            if c['n'] >= 3 and c['n'] * c['w'] <= 12: fams.append((os.path.basename(p), c))
        except Exception: pass
    res = {}
    for name, c in fams:
        F = Fam(c); best = None
        for k in range(F.n):
            A, B, Bp, mr, rd = analyse(F, k)
            t = (A + B, A, B, Bp, mr, k)
            if best is None or t < best[0]: best = (t, rd)
        t = best[0]; key = (F.n, F.w)
        print(f"{name}\tn={F.n} w={F.w} N={F.N}\tmin_k(A+B)={t[0]} A={t[1]} B={t[2]} B'={t[3]} minreaders={t[4]} k={t[5]} readers={best[1]} ok={kf.sort_ok(c,F.cols)}", flush=True)
        r = res.setdefault(key, [10**9]*4); 
        r[0] = min(r[0], t[0]); r[1] = min(r[1], t[1]); r[2] = min(r[2], t[3]); r[3] = min(r[3], t[4])
    print("SUMMARY (n,w): min(A+B) min(A) min(B') min(readers)")
    for k, v in sorted(res.items()): print(k, v)
