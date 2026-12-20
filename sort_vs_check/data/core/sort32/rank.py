"""rank-based form: given the 3 whole-key comparisons [a<=b],[b<=c],[a<=c] as free extra inputs, min gates for the 6
sorted output bits (exact on all 64 rows). The comparisons themselves cost >= 10 extra (pair of LE_2 = 10 exact).
usage: rank.py G0 G1 T"""
import sys, time, multiprocessing as mp
import wres
from pysat.solvers import Cadical153
G0,G1,T=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3])
key=lambda r,k: (((r>>k)&1)<<1)|((r>>(3+k))&1)
pats=[]; 
for r in range(64):
    a,b,c=key(r,0),key(r,1),key(r,2)
    pats.append(tuple((r>>i)&1 for i in range(6))+(int(a<=b),int(b<=c),int(a<=c)))
req=[[(o>>r)&1 for r in range(64)] for o in wres.OUTS]
def run(G,q):
    wres.BUDGET=10**12
    import pysat.solvers
    res=wres.exact(9,pats,req,G,0) ; q.put(res)
for G in range(G0,G1+1):
    # exact() tries all sizes 0..G; restrict by calling with maxg=G but it starts at 0: fine for small G
    t0=time.time(); q=mp.Queue(); p=mp.Process(target=run,args=(G,q)); p.start(); p.join(T)
    if p.is_alive(): p.terminate(); print(f'<= {G}: TIMEOUT {T}s',flush=True); break
    r=q.get(); print(f'<= {G}: {"SAT" if r else "UNSAT"} {time.time()-t0:.0f}s',r,flush=True)
    if r: break
