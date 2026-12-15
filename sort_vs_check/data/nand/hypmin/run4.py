"""min drop over K<=Kmax for a (hyp, sub, fan) setting; scan d upward. usage run4.py n Kmax tmo sub fan(0/1) hyp"""
import sys
from hypmin import *
n,Kmax,tmo,sub,fan,name=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],bool(int(sys.argv[5])),sys.argv[6]
T={r:thr(n,r) for r in range(1,n+2)}
H={'H0':[],'min':[T[n+1]],'min+2nd':[T[n+1],T[n]],'all':[T[r] for r in range(1,n+2)]}
for K in range(1,Kmax+1):
    res=None
    for d in range(0,K+1):
        st,t=solve(n,K,d,H[name],None,tmo,witness=(sub=='zero'),prune=(sub=='zero' or name!='H0'),sub=sub,fan=fan)
        if st=='SAT': res=drop_of(n,t,sub);fam=[''.join(map(str,x)) for x in t];break
        if st=='TIMEOUT': res='T';break
    print(name,sub,'fan' if fan else 'nofan','n=%d K=%d'%(n,K),'mindrop',res,fam if res not in (None,'T') and res<=3 else '',flush=True)
