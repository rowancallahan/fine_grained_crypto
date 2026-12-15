import sys,time
from ranks4_uniq import *
n,K0,K1,md,which,hyp=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),sys.argv[5],sys.argv[6]
T = {r: thr(n, r) for r in range(1, n+2)}
H={'mm':[T[n+1],T[1]],'m2':[T[n+1],T[n]],'m23':[T[n+1],T[n],T[n-1]],'m2M':[T[n+1],T[n],T[1]],'m3':[T[n+1],T[n-1]]}[hyp]
ev=[p for p in range(1<<(n+1)) if p&1==0]
res={r:[T[r][p] for p in ev] for r in T}
U={'none':[], 'T':[res[1]],'s':[res[n]],'Ts':[res[1],res[n]],'3':[res[n-1]] if n>=2 else []}[which]
for K in range(K0,K1+1):
    t0=time.time(); st,tabs=solve_d2(n,K,md,H,U,tmo=600)
    print(hyp,which,'n=%d K=%d deaths<=%d'%(n,K,md),st,'%.0fs'%(time.time()-t0),flush=True)
    if st=='SAT': print('  drop',drop_of(n,tabs),[''.join(map(str,t)) for t in tabs],flush=True)
