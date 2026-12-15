"""strategy g test: two-key reduction. For every ordered pair (A,C) of keys and extreme values, compute
lA=loss(A:=a), lC=loss(C:=c), lAC=loss(A:=a,C:=c) (as class counts of the family), and charge=lAC-lC
(classes alive under C-fix, dead under both = 'deaths attributable to A in the two-key family S|C').
Claim G1: lA >= charge - slack (transfer of the two-key charge to the single fixing).  Report min(lA-charge), max."""
import sys, json
from verify_sl import *
def loss_fixed(c,R,fixed):
    V=R['V']; g,f,S2,F2=restricted(c,fixed,R['var'],R['wires'],V)
    return R['N']-count(g,f,S2,F2)
def kf(w,k,val): return {k*w+j:(val>>(w-1-j))&1 for j in range(w)}
for fn in sys.argv[1:]:
    c=json.load(open(fn)); n,w=c['n'],c['w']; R=checks(c)
    L={}
    for k in range(n):
        for v in (0,(1<<w)-1): L[(k,v)]=loss_fixed(c,R,kf(w,k,v))
    print(fn,'N',R['N'],'2w',2*w,'single min/max',min(L.values()),max(L.values()))
    worst=None
    for A in range(n):
      for C in range(n):
        if A==C: continue
        for a in (0,(1<<w)-1):
          for cv in (0,(1<<w)-1):
            f=kf(w,A,a); f.update(kf(w,C,cv))
            lAC=loss_fixed(c,R,f); ch=lAC-L[(C,cv)]
            d=L[(A,a)]-ch
            if worst is None or d<worst[0]: worst=(d,A,a,C,cv,L[(A,a)],L[(C,cv)],lAC)
    print('  min over pairs of lA-charge =',worst)
