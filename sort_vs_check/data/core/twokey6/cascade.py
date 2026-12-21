"""classify cascade degenerate gates (not reading the tied pair) under the best top tie and the middle tie."""
import pickle,glob; from tk import *
from an import restrict_fam
from collections import Counter
fams={}
for fn in glob.glob('/tmp/claude-0/s/601994350410/scratchpad/sort23_*.pkl'): fams.update(pickle.load(open(fn,'rb')))
n=6; iv4=set(lib.invars(4)); FULL=(1<<16)-1
triv=lambda x: x==0 or x in iv4
for j in (0,1):
    C=Counter(); R=Counter()
    for f,g in fams.items():
        tts=lib.evalc(n,g); xa,xb=2*j,2*j+1; best=None
        for c in (0,1):
            raw,_=restrict_fam(tts,n,{xa:c,xb:c}); img=[norm(x,4) for x in raw]
            kinds=Counter(); deg=0
            for k,(a,b,op) in enumerate(g):
                node=n+k
                if not (triv(img[node]) or img[node]==img[a] or img[node]==img[b]): continue
                deg+=1
                if a in (xa,xb) or b in (xa,xb): kinds['direct']+=1
                elif img[a]==0 or img[b]==0: kinds['input-constant']+=1
                elif img[a]==img[b]: kinds['inputs-merged']+=1
                elif triv(img[node]): kinds['becomes-literal']+=1
                else: kinds['absorbing']+=1
            if best is None or deg>best[0]: best=(deg,kinds)
        C[tuple(sorted(best[1].items()))]+=1
    print('level',j,'best tie: kinds of degenerate gates: count (top 12)')
    for k,v in C.most_common(12): print('  ',dict(k),v)
