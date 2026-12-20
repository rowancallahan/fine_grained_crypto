"""coarse features of a class c (normalised tt) of a width-w three-key family."""
from common import *
_c={}
def support(t,m):
    return [i for i in range(m) if any(((t>>r)&1)!=((t>>(r|1<<i))&1) for r in range(1<<m) if not (r>>i)&1)]
def anfdeg(t,m):
    a=[(t>>r)&1 for r in range(1<<m)]
    for i in range(m):
        for r in range(1<<m):
            if (r>>i)&1: a[r]^=a[r^(1<<i)]
    return max([bin(r).count('1') for r in range(1<<m) if a[r]]+[0])
OUTS={}
def feat(c,w,names):
    k=(c,w)
    if k not in _c:
        m=nv(w); s=support(c,m); lv=sorted(set(i//3 for i in s))
        if w not in OUTS: OUTS[w]={norm(o,m):i for i,o in enumerate(sort_outs(w))}
        ntop=sum(1 for i in s if i<3)
        _c[k]=dict(toppure=int(lv==[0]), ntop=ntop, nlev=len(lv), deep=w-1-max(lv), shallow=min(lv),
                   isout=int(c in OUTS[w]), outlev=(OUTS[w][c]//3 if c in OUTS[w] else -1),
                   deg=min(anfdeg(c,m),4), nsup=min(len(s),6))
    d=_c[k]; return tuple(d[n] for n in names)
FEATS={'P':('toppure',),'A':('toppure','ntop'),'B':('toppure','ntop','isout','nlev'),
       'C':('toppure','ntop','isout','outlev','nlev','deep','shallow','deg','nsup')}
