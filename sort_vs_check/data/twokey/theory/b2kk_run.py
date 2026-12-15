"""usage: b2kk_run.py n w mode [exact_t] [name-filter]   -> JSON lines to stdout (one per circuit)"""
import sys, json, time; sys.path.insert(0,'.')
from b2kk_lib import *
n, w, mode = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
et = int(sys.argv[4]) if len(sys.argv) > 4 else 15
filt = sys.argv[5] if len(sys.argv) > 5 else ''
best = {}
for k in (n-1,):
    p = os.path.join(MACH,'circuits',f'sort_{k}_{w}.json')
    if os.path.exists(p): best[k] = len(json.load(open(p))['gates'])
for nm, C in circuits(n, w).items():
    if filt and filt not in nm: continue
    t = time.time()
    N, rows = kill_table(C, mode, et)
    mx = max(rows, key=lambda r: r['kprime']); mn = min(rows, key=lambda r: r['kprime'])
    rec = dict(n=n, w=w, circ=nm, mode=mode, size=len(live(C)), N=N, max_kprime=mx['kprime'], argmax=(mx['k'], mx['c']),
               min_kprime=mn['kprime'], max_killsyn=max(r['kill_syn'] for r in rows), max_killcone=max(r['kill_cone'] for r in rows),
               M_at_max=(mx['M_exact'] if mx['M_exact'] is not None else mx['M_cone']), exact_at_max=mx['exact'],
               best_nm1=best.get(n-1), t=round(time.time()-t,1), t4w1=4*w-1, per_kc=[(r['k'],r['c'],r['kprime']) for r in rows])
    print(json.dumps(rec), flush=True)
