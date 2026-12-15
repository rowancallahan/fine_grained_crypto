"""dead members vs union of A over all (partner i, sigma); and dead members with support"""
import itertools
from selector import *
agg={}
for name,c in circuits():
    n,w=c.n,c.w
    if (n,w) not in [(3,2),(3,3),(4,2),(4,3)]: continue
    cl=c.classes(); A=c.atoms(); mem=list(cl)
    for k in range(n):
        UA=set()
        for i in range(n):
            if i==k: continue
            oth=[o for o in range(n) if o not in (k,i)]
            for sg in itertools.product((0,1),repeat=len(oth)):
                asg=dict(zip(oth,sg))
                for f in mem:
                    g=restrict_set(c,f,asg)
                    if g==0 or g==c.M or g in A: continue
                    if depends(c,g,k): UA.add(f)
        for s in (0,1):
            res,dead,ml=kdeath(c,cl,A,k,s)
            r=agg.setdefault((n,w),[]); r.append((name,k,s,len(dead),len(dead&UA),len(UA),len(mem),ml))
for cell,L in sorted(agg.items()):
    # at argmax kill per circuit
    byc={}
    for x in L: byc.setdefault(x[0],[]).append(x)
    unc=min(max(v[3]-v[4] for v in vs) for vs in byc.values())
    print(cell,'dead not in any A_i(sigma) (at the choice maximizing that count; min over circuits of max):',unc,
      '| min over all (circuit,k,s) of dead-not-in-unionA:',min(v[3]-v[4] for v in L),'max:',max(v[3]-v[4] for v in L),
      '| dead in unionA min over circuits of max over (k,s):',min(max(v[4] for v in vs) for vs in byc.values()),
      '| unionA/M min:',min(v[5]/v[6] for v in L))
