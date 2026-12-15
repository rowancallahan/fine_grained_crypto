"""usage: run2.py n Kmin Kmax tmo hyp  -- for each K: SAT/UNSAT for drop<=3 and drop<=4"""
import sys, time
from hypmin import *
n, K0, K1, tmo, name = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
T = {r: thr(n, r) for r in range(1, n+2)}
H = {'H0': ([], None), 'min': ([T[n+1]], None), 'min+fres': ([T[n+1]], 'fres'),
     'min+2nd': ([T[n+1], T[n]], None), '2nd': ([T[n]], None), 'min+max': ([T[n+1], T[1]], None),
     'min+2nd+3rd': ([T[n+1], T[n], T[n-1]], None), 'min+2nd+max': ([T[n+1], T[n], T[1]], None), 'all': ([T[r] for r in range(1, n+2)], None)}
req, extra = H[name]
for K in range(K0, K1+1):
    row = []
    for d in (3, 4):
        t0 = time.time(); st, tabs = solve(n, K, d, req, extra, tmo)
        row.append('d<=%d:%s(%.0fs)' % (d, st, time.time()-t0))
        if st == 'SAT': row.append('real=%d fam=%s' % (drop_of(n, tabs), [''.join(map(str, t)) for t in tabs]))
    print(name, 'n=%d K=%d' % (n, K), ' '.join(row), flush=True)
