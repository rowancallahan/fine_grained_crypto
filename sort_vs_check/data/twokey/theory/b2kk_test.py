import sys; sys.path.insert(0,'.')
from b2kk_lib import *
import time
for (n,w) in [(3,2),(3,3),(4,3)]:
    cs = circuits(n,w)
    for nm,C in cs.items():
        for mode in ('sem','struct'):
            t=time.time(); N,rows=kill_table(C,mode,exact_t=20)
            print(n,w,nm,mode,'N',N,'kprime',[(r['kprime'],r['kill_syn'],r['kill_cone']) for r in rows][:4],'max',max(r['kprime'] for r in rows),'M',[r['M_exact'] or r['M_cone'] for r in rows][:2], round(time.time()-t,1),flush=True)
