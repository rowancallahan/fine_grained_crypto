"""Strategy (c): bit-by-bit peel. For each key k and each bit value b in {0,1}, fix MSB-first prefixes c_0..c_{t-1}=b
and report cumulative loss L(k,b,t) (classes dying) ; marginal = L(t)-L(t-1).  Uses verify_sl tables/restricted/count."""
import sys, json, glob
import verify_sl as V
import kf

def prefix_losses(c, R):
    n, w, Vv = c['n'], c['w'], R['V']
    res = {}
    for k in range(n):
        for b in (0, 1):
            L = [0]
            for t in range(1, w + 1):
                fixed = {k * w + j: b for j in range(t)}
                g, f, S2, F2 = V.restricted(c, fixed, R['var'], R['wires'], Vv)
                L.append(R['N'] - V.count(g, f, S2, F2))
            res[(k, b)] = L
    return res

def run(c, name):
    R = V.checks(c)
    assert R['exact'], name
    P = prefix_losses(c, R)
    n, w = c['n'], c['w']
    print(f"{name} n={n} w={w} N={R['N']}")
    for (k, b), L in P.items():
        print(f"   key{k}:={b}^t  cum={L}  marg={[L[i+1]-L[i] for i in range(w)]}")
    # adaptive extreme: max over (k,b) of final loss
    best = max(L[-1] for L in P.values()); mn = min(L[-1] for L in P.values())
    # greedy per-bit adaptive (fixed key, bit chosen greedily in {0,1} MSB first) is NOT extreme; report anyway
    print(f"   extreme final: max={best} min={mn}  max/w={best/w:.2f}")
    return P

if __name__ == '__main__':
    for f in sys.argv[1:]:
        if f.startswith('net:'):
            n, w = map(int, f[4:].split(',')); run(kf.network_sorter(n, w), f)
        else:
            run(json.load(open(f)), f)
