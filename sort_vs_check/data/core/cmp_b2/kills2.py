import sys,collections
from kills import *
import numpy as np
from sch import LE
w=int(sys.argv[2]);n,circs=parse(sys.argv[1],w)
S=len(circs[0]);f=LE(w)
names=[f"a{i}" for i in range(w)]+[f"b{i}" for i in range(w)]
def ess(t):
    return sum(1 for i in range(t.ndim) if not np.array_equal(np.take(t,0,axis=i),np.take(t,1,axis=i)))
lost={}
for x in range(n):
    for c in (0,1):
        lost[(x,c)]=n-ess(np.take(f,c,axis=x))
dist=collections.Counter()
for ci,c in enumerate(circs):
    best=max(S-simulate(n,c,x,cc)-2*lost[(x,cc)] for x in range(n) for cc in (0,1))
    dist[best]+=1
print("max over (x,c) of kills-2*lost:",dict(dist))
print("lost table",{(names[x],c):l for (x,c),l in lost.items()})
