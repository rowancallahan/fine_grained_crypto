"""degsix.py's count on the exported JSON circuits (for timing/comparison with `lake exe degsix`)."""
import json,sys; from tk import *
from an import restrict_fam
from collections import Counter
def D(gl,n,j,c):
    g=[(a,b,((tt>>2)&1,(tt>>1)&1,(tt>>3)&1)) for a,b,tt in gl]
    tts=lib.evalc(n,g); fix={2*j:c,2*j+1:c}; raw,m=restrict_fam(tts,n,fix); F=(1<<(1<<m))-1
    return sum(1 for a,b,op in g if raw[a] in (0,F) or raw[b] in (0,F) or raw[a]==raw[b] or raw[a]==(~raw[b])&F)
for p in sys.argv[1:]:
    d=json.load(open(p)); n,w=d['n'],d['w']
    print(p,sorted(Counter(max(D(g,n,j,c) for j in range(w) for c in (0,1)) for g in d['circuits']).items()))
