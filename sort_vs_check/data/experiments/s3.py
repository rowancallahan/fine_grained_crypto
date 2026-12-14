import sys, json, time
from satenum import solve, decode
from pysat.solvers import Solver
n,w,s,extra=map(int,sys.argv[1:5])
ctx=solve('sort',n,w,s,extra=extra)
t=time.time(); S=Solver(name='cadical153',bootstrap_with=ctx['cl'])
ok=S.solve()
print(n,w,s,extra,'SAT' if ok else 'UNSAT',round(time.time()-t,1),flush=True)
if ok: print(json.dumps(decode(ctx,set(l for l in S.get_model() if l>0))))
