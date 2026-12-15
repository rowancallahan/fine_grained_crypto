"""Family-independent part: U_out = span(1, inputs, true sorted outputs). kernel dim of restriction to {key k = c} minus w."""
import sys, numpy as np, itertools
from strategy_f import rank, toint
def run(n,w):
    V=n*w; idx=np.arange(1<<V,dtype=np.int64)
    keys=np.stack([(idx>>((n-1-i)*w))&((1<<w)-1) for i in range(n)])
    s=np.sort(keys,axis=0)
    X=[((idx>>(V-1-v))&1).astype(np.uint8) for v in range(V)]
    Y=[((s[i]>>(w-1-j))&1).astype(np.uint8) for i in range(n) for j in range(w)]
    fam=[np.ones(1<<V,dtype=np.uint8)]+X+Y
    d=rank([toint(f) for f in fam]); out=[]
    for k in (0,):
        for val in (0,(1<<w)-1):
            sel=np.ones(1<<V,bool)
            for j in range(w): sel&=(X[k*w+j]==((val>>(w-1-j))&1))
            out.append(d-rank([toint(f[sel]) for f in fam])-w)
    print(n,w,'dimUout-1-V',d-1-V,'outrank-loss',out,'4w-2',4*w-2,'2w',2*w)
for n,w in [(2,2),(3,2),(4,2),(2,3),(3,3),(4,3),(2,4),(3,4),(5,2)]: run(n,w)
