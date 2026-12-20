"""|K| (first non-symmetric gate + top-pair-only classes) over the stored SORT(2,3) circuits."""
import pickle,glob; from tk import *
from collections import Counter
fams={}
for fn in glob.glob('/tmp/claude-0/s/601994350410/scratchpad/sort23_*.pkl'): fams.update(pickle.load(open(fn,'rb')))
n=6; R=1<<n
def swap01(t): return sum(1<<r for r in range(R) if (t>>((r&~3)|((r&1)<<1)|((r>>1)&1)))&1)
def support(t): return [i for i in range(n) if any(((t>>r)&1)!=((t>>(r|1<<i))&1) for r in range(R) if not (r>>i)&1)]
D=Counter()
for f,g in fams.items():
    tts=lib.evalc(n,g)[n:]
    first=next(t for t in tts if swap01(t)!=t)
    top={norm(t,n) for t in tts if set(support(t))<={0,1}}
    K=top|{norm(first,n)}
    kill=max(len(f)-len(residual_family(f,n,{0:c,1:c})[0]) for c in (0,1))
    D[(len(K),kill)]+=1
print('(|K|, best top-tie kill): count'); [print(' ',k,v) for k,v in sorted(D.items())]
