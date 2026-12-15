"""rl* = (Phi(S)-Phi(S|rho)) - w = rl_no + slack  versus rl_all."""
import os, collections
from phi import *
gap=collections.Counter(); best=collections.Counter(); tot=0; mn={}
for fn in files():
    try: c=load(fn)
    except Exception: continue
    if not c or c['n']<3 or c['n']*c['w']>12: continue
    B=build(c)
    if not exact_sorter(B): continue
    n,w,V,FULL=B['n'],B['w'],B['V'],B['FULL']; I0=base(B)
    allw=[FULL]+B['vt']+list(I0.cls.values()); Uno=[FULL]+B['vt']+I0.nonout
    assert I0.Phi==rank(Uno)-1
    rows=[]
    for k in range(n):
        for val in (0,(1<<w)-1):
            I1,M,fx=restrict(B,k,val)
            ra=rank(allw)-rank([t&M for t in allw])-w
            rs=I0.Phi-I1.Phi-w
            rn=rank(Uno)-rank([t&M for t in Uno])-w
            rows.append((ra,rs,rn)); gap[ra-rs]+=1
    bs=max(r[1] for r in rows); ba=max(r[0] for r in rows)
    best[ba-bs]+=1; key=(n,w); mn[key]=min(mn.get(key,99),bs-(4*w-2))
print('rl_all - rl* over fixings',dict(gap)); print('best-fixing max rl_all - max rl*',dict(best)); print('min over fams of max rl* -(4w-2)',mn)
