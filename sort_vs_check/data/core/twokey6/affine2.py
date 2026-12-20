import pickle,glob; from tk import *
from an import restrict_fam
from collections import Counter
fams={}
for fn in glob.glob('/tmp/claude-0/s/601994350410/scratchpad/sort23_*.pkl'): fams.update(pickle.load(open(fn,'rb')))
n=6; XOR=(1,1,0); F16=(1<<16)-1
nrm=lambda s: (~s&F16) if s&1 else s
def quad(t): return [sum(1<<r for r in range(16) if (t>>(xy|(r<<2)))&1) for xy in range(4)]
X=Counter()
for f,g in fams.items():
    tts=lib.evalc(n,g); Q=[quad(t) for t in tts]
    aff=lambda k: (Q[k][0]^Q[k][1]^Q[k][2]^Q[k][3])==0
    best=0
    for c in (0,1):
        raw,_=restrict_fam(tts,n,{0:c,1:c}); img=[norm(x,4) for x in raw]
        rd={k for k,(a,b,_) in enumerate(g) if a in (0,1) or b in (0,1)}
        C={k for k in range(len(g)) if img[n+k]==0}
        succ={k for k,(a,b,_) in enumerate(g) if (a-n) in C or (b-n) in C}
        best=max(best,len(rd|succ))
    st='none'
    for k,(a,b,op) in enumerate(g):
        if op==XOR or a in (0,1) or b in (0,1): continue
        if aff(a) and aff(b) and not aff(n+k):
            st='merging' if nrm(Q[a][0])==nrm(Q[b][0]) else 'non-merging'
    # inputs of affine type for the 45 deeper cases: are the merged gate's inputs affine?
    X[(best,st)]+=1
print('(R u Succ(C) at best c, affine-input AND gate status): count'); [print(' ',k,v) for k,v in sorted(X.items())]
