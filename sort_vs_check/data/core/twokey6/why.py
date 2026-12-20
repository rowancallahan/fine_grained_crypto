"""classify what dies under the best top tie in SORT(2,3) families; also max kill over all ties (any level)."""
import pickle,glob; from tk import *
from an import restrict_fam
from collections import Counter
fams={}
for fn in glob.glob('/tmp/claude-0/s/601994350410/scratchpad/sort23_*.pkl'): fams.update(pickle.load(open(fn,'rb')))
n=6; iv=lib.invars(4)
def support(t,m): return [i for i in range(m) if any(((t>>r)&1)!=((t>>(r|1<<i))&1) for r in range(1<<m) if not (r>>i)&1)]
C=Counter(); M=Counter(); ex={}
for f in fams:
    best=None
    for c in (0,1):
        res,m=restrict_fam(list(f),n,{0:c,1:c})
        img=[norm(x,m) for x in res]
        topo=sum(1 for t in f if set(support(t,n))<= {0,1})
        triv=sum(1 for x,t in zip(img,f) if (x==0 or x in iv) and not set(support(t,n))<={0,1})
        kill=len(f)-len(set(x for x in img if x and x not in iv))
        merges=kill-topo-triv
        if best is None or kill>best[0]: best=(kill,topo,triv,merges)
    C[best]+=1
    alt=max(len(f)-len(residual_family(f,n,{2*l:c,2*l+1:c})[0]) for l in range(3) for c in (0,1))
    M[alt]+=1
print('best top tie: (kill, top-pair-only classes, other classes becoming literal/const, merges):'); 
for k,v in sorted(C.items()): print(' ',k,v)
print('max kill over ties at ANY level:',sorted(M.items()))
