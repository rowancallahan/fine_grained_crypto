"""usage: run5.py n K0 K1 tmo hyp sub fan -- SAT/UNSAT for drop<=3 and <=4 at each K"""
import sys, time
from hypmin import *
n,K0,K1,tmo,name,sub,fan=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),sys.argv[5],sys.argv[6],bool(int(sys.argv[7]))
T={r:thr(n,r) for r in range(1,n+2)}
H={'H0':[],'min':[T[n+1]],'min+2nd':[T[n+1],T[n]],'min+max':[T[n+1],T[1]],'all':[T[r] for r in range(1,n+2)]}
for K in range(K0,K1+1):
    row=[]
    for d in (3,4):
        t0=time.time();st,t=solve(n,K,d,H[name],None,tmo,witness=(sub=='zero'),prune=(sub=='zero' or name!='H0'),sub=sub,fan=fan)
        row.append('d<=%d:%s(%.0fs)'%(d,st,time.time()-t0))
        if st=='SAT': row.append('real=%d %s'%(drop_of(n,t,sub),[''.join(map(str,x)) for x in t]))
    print(name,sub,'fan' if fan else 'nofan','n=%d K=%d'%(n,K),' '.join(row),flush=True)
