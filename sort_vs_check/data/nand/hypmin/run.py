import sys, time
from hypmin import *
n = int(sys.argv[1]); Kmax = int(sys.argv[2]); tmo = int(sys.argv[3]); Dmax = int(sys.argv[4])
sel = sys.argv[5].split(',') if len(sys.argv) > 5 else None
T = {r: thr(n, r) for r in range(1, n+2)}
H = {'H0': ([], None), 'min': ([T[n+1]], None), 'min+fres': ([T[n+1]], 'fres'),
     'min+2nd': ([T[n+1], T[n]], None) if n >= 1 else None}
if n >= 2:
    H['2nd'] = ([T[n]], None); H['min+max'] = ([T[n+1], T[1]], None)
    H['min+2nd+3rd'] = ([T[n+1], T[n], T[n-1]], None)
H['all'] = ([T[r] for r in range(1, n+2)], None)
for name, v in H.items():
    if v is None or (sel and name not in sel): continue
    req, extra = v
    out = []
    for K in range(1, Kmax+1):
        t0 = time.time()
        # minimal d in 0..Dmax+? such that a family of exactly K members has drop<=d
        res = None
        for d in range(0, K+1):
            st, tabs = solve(n, K, d, req, extra, tmo)
            if st == 'SAT': res = (d, tabs); break
            if st == 'TIMEOUT': res = ('T', None); break
        if res is None: out.append((K, 'UNSAT')); continue
        d, tabs = res
        if d == 'T': out.append((K, 'timeout')); print(name, 'K', K, 'timeout', flush=True); continue
        real = drop_of(n, tabs)
        out.append((K, real))
        print(name, 'n=%d K=%d mindrop=%d (%.1fs)' % (n, K, real, time.time()-t0), flush=True)
        if real <= Dmax: print('   family:', [''.join(map(str, t)) for t in tabs], flush=True)
