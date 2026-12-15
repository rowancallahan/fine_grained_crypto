"""Lemma Z (rigorous): fix rho. C = nontrivial classes constant under rho; T' = classes (not in C) all of whose gates have an
input that is a rho-fixed variable or a wire of a class in C.  Then loss(rho) >= |C|+|T'|  (image of Z=C u T' lies in image of
non-Z classes u trivial, by induction in SL order).  Report |C|, |T'|, loss for every extreme fixing; flag max_k Z < 4w."""
import sys, json
import verify_sl as V, kf
def run(c, name, verbose=True):
    R = V.checks(c); n, w, Vv = c['n'], c['w'], R['V']; S, F = R['S'], R['FULL']
    triv = {0} | {V.canon(x, S, F) for x in R['var']}
    wires = R['wires']
    cls = {}
    for t, (op, a, b) in enumerate(c['gates']):
        cl = V.canon(wires[Vv + t], S, F)
        if cl not in triv: cls.setdefault(cl, []).append((a, b))
    def cl_of(i): return None if i < 0 else V.canon(wires[i], S, F)
    out = {}
    for k in range(n):
        for val in (0, (1 << w) - 1):
            fixed = {k * w + j: (val >> (w - 1 - j)) & 1 for j in range(w)}
            keep = [a for a in range(1 << Vv) if all(((a >> v) & 1) == b for v, b in fixed.items())]
            S2 = len(keep); F2 = (1 << S2) - 1
            C = {cl for cl in cls if V.restrict(cl, 0, keep) in (0, F2)}
            def deadwire(i):
                if i == -1 or i in fixed: return True
                if i < Vv: return False
                cc = cl_of(i)
                return cc in C or cc in triv and cc == 0
            Tp = {cl for cl, gs in cls.items() if cl not in C and all(deadwire(a) or deadwire(b) for a, b in gs)}
            loss = V.keyloss(c, R, k, val)
            out[(k, val)] = (len(C), len(Tp), loss)
    best = max(x[0] + x[1] for x in out.values())
    print(f"{name} n={n} w={w} N={len(cls)} 4w={4*w}  max_rho Z={best}  " + " ".join(f"k{k}:{val:b}=({a}+{b}|L{l})" for (k, val), (a, b, l) in out.items()))
    return best
for f in sys.argv[1:]:
    if f.startswith('net:'):
        n, w = map(int, f[4:].split(',')); run(kf.network_sorter(n, w), f)
    else: run(json.load(open(f)), f)
