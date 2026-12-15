"""usage: b2pb_run.py n w [name-filter] [tmax] -> per circuit, per (k,c,order) per-bit kill' (JSON lines)"""
import sys, json
sys.path.insert(0, '.')
from b2pb_lib import *
n, w = int(sys.argv[1]), int(sys.argv[2]); filt = sys.argv[3] if len(sys.argv) > 3 else ''
tmax = int(sys.argv[4]) if len(sys.argv) > 4 else 15
keys = [int(x) for x in sys.argv[5].split(',')] if len(sys.argv) > 5 else range(n)
for nm, C in circuits(n, w).items():
    if filt and filt not in nm: continue
    for k in keys:
        for c in (0, 1):
            for oname, order in (('msb', list(range(w))), ('lsb', list(range(w - 1, -1, -1)))):
                if c == 1 and oname == 'lsb': continue
                t = time.time(); rows = perbit(C, k, c, order, 'sem', tmax)
                print(json.dumps(dict(n=n, w=w, circ=nm, k=k, c=c, order=oname, kp=[r['kp'] for r in rows[1:]], M=[r['M'] for r in rows],
                  exact=all(r['exact'] for r in rows), rows=rows[1:], t=round(time.time()-t, 1))), flush=True)
