"""min drop for hypothesis at fixed K by scanning d upward. usage run3.py n K hyp dstart dend tmo"""
import sys, time
from hypmin import *
n,K,name,d0,d1,tmo=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6])
T={r:thr(n,r) for r in range(1,n+2)}
H={'all':[T[r] for r in range(1,n+2)],'min+2nd+3rd':[T[n+1],T[n],T[n-1]],'min+2nd':[T[n+1],T[n]]}
for d in range(d0,d1+1):
    t=time.time();st,tabs=solve(n,K,d,H[name],None,tmo)
    print(name,'n=%d K=%d d<=%d %s %.0fs'%(n,K,d,st,time.time()-t),(drop_of(n,tabs),[''.join(map(str,x)) for x in tabs]) if tabs else '',flush=True)
    if st=='SAT':break
