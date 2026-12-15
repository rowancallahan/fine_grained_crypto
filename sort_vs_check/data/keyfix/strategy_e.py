"""Strategy (e): combined menu {layer fixings Z(j,c), key fixings k:=0^w/1^w, double fixings (key,layer)}.
For each stored family: L=max layer kill, K=max key kill, max(L,K), D=max double kill, plus the per-family 'sequential gap'
D - (K_best_for_that_key + layer kill on residual) is not computed; we report raw numbers.
usage: python3 strategy_e.py fam.json ..."""
import sys, json
import verify_sl as V

def kill(c, R, fixed):
    g, f, S2, F2 = V.restricted(c, fixed, R['var'], R['wires'], R['V'])
    return R['N'] - V.count(g, f, S2, F2)

def run(path):
    c = json.load(open(path)); m, w = c['n'], c['w']; R = V.checks(c)
    if not (R['valid'] and R['exact']): return None
    Z = {}
    for j in range(w):
        for b in (0, 1):
            Z[(j, b)] = kill(c, R, {i * w + j: b for i in range(m)})
    Kk = {}
    for k in range(m):
        for b in (0, 1):
            Kk[(k, b)] = kill(c, R, {k * w + j: b for j in range(w)})
    D = {}
    for k in range(m):
        for b in (0, 1):
            for j in range(w):
                for b2 in (0, 1):
                    fx = {k * w + jj: b for jj in range(w)}
                    fx.update({i * w + j: b2 for i in range(m) if i != k})
                    D[(k, b, j, b2)] = kill(c, R, fx)
    L, K = max(Z.values()), max(Kk.values())
    Lmin, Kmin = min(Z.values()), min(Kk.values())
    Dmax = max(D.values()); arg = max(D, key=D.get)
    # best sequential guess: max over the same pairs of Kk + Z (what separate bounds would add)
    return dict(path=path, m=m, w=w, N=R['N'], L=L, K=K, Lmin=Lmin, Kmin=Kmin, Dmax=Dmax, arg=arg,
                seq=max(Kk[(k, b)] for (k, b) in Kk) , tgtL=4 * (m - 1), tgtK=4 * w - 2, sumproved=2 * (m - 1) + 2 * w)

if __name__ == '__main__':
    print("file m w N | L K (max) | Lmin Kmin | max(L,K) | Dmax | proved 2(m-1)+2w | target 4(m-1)+4w-2")
    for p in sys.argv[1:]:
        r = run(p)
        if r is None: print(p, 'skip'); continue
        print(f"{p.split('/')[-2]}/{p.split('/')[-1]} m={r['m']} w={r['w']} N={r['N']} | L={r['L']} K={r['K']} | Lmin={r['Lmin']} Kmin={r['Kmin']} | maxLK={max(r['L'],r['K'])} | Dmax={r['Dmax']} | {r['sumproved']} | {r['tgtL']+r['tgtK']}", flush=True)
