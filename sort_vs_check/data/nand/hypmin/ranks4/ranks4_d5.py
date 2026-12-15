import sys,time
import sys, os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from hypmin import *
n,K0,K1,D,hyp,tmo=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),sys.argv[5],int(sys.argv[6])
T = {r: thr(n, r) for r in range(1, n+2)}
H={'m2M':[T[n+1],T[n],T[1]],'m23':[T[n+1],T[n],T[n-1]],'m2':[T[n+1],T[n]],'mm':[T[n+1],T[1]]}[hyp]
for K in range(K0,K1+1):
    t0=time.time(); st,tabs=solve(n,K,D,H,None,tmo)
    print(hyp,'n=%d K=%d d<=%d'%(n,K,D),st,'%.0fs'%(time.time()-t0),flush=True)
    if st=='SAT': print('  drop',drop_of(n,tabs),[''.join(map(str,t)) for t in tabs],flush=True)
