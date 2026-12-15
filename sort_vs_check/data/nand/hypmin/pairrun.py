"""Pair-of-keys (w=1): x,x' := 0 simultaneously, other keys y_1..y_n, strict deaths (members whose image is an atom).
usage: pairrun.py n hyp K0 K1 tmo dlist  ; hyp: min2 (T_{n+2},T_{n+1}), min3 (+T_n), all, min (T_{n+2} only), H0 (none; weak: require nothing)"""
import sys, time
import hypmin2 as H
n, name, K0, K1, tmo = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
ds = [int(x) for x in sys.argv[6].split(',')]
H.NV = n+2
P = 1 << H.NV
thr = lambda r: [1 if bin(p).count('1') >= r else 0 for p in range(P)]
T = {r: thr(r) for r in range(1, n+3)}
req = {'min': [T[n+2]], 'min2': [T[n+2], T[n+1]], 'min3': [T[n+2], T[n+1], T[n]], 'all': [T[r] for r in range(1, n+3)], 'H0': []}[name]
A = H.atoms(n); at = {tuple(v) for v in A.values()}
req = [t for t in req if tuple(t) not in at]
ev = [p for p in range(P) if p & 3 == 0]
atres = {tuple(A[a][p] for p in ev) for a in A if a not in ('v0','v1')} | {tuple([0]*len(ev))}
def deaths(tabs): return sum(1 for t in tabs if tuple(t[p] for p in ev) in atres)
for K in range(K0, K1+1):
    row = []
    for d in ds:
        t0 = time.time(); st, tabs = H.solve(n, K, K - (K - d), req, None, tmo, strict=True) if False else (None, None)
        # strict deaths <= d  <=>  #nonatom >= K-d : reuse drop<=d encoding (drop counts first = nonatom in strict mode)
        st, tabs = H.solve(n, K, d, req, None, tmo, strict=True)
        row.append('deaths<=%d:%s(%.0fs)' % (d, st, time.time()-t0))
        if st == 'SAT':
            row.append('real=%d %s' % (deaths(tabs), [''.join(map(str, t)) for t in tabs])); break
    print(name, 'n=%d K=%d' % (n, K), ' '.join(row), flush=True)
