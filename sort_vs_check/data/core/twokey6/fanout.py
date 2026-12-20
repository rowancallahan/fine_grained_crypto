"""degenerate gates (derivation level) under the top tie, by fan-out pattern of x=a_top, y=b_top."""
import pickle,glob; from tk import *
from an import restrict_fam
from collections import Counter
fams={}
for fn in glob.glob('/tmp/claude-0/s/601994350410/scratchpad/sort23_*.pkl'): fams.update(pickle.load(open(fn,'rb')))
n=6; iv4=set(lib.invars(4))
P=Counter(); EX={}
for f,g in fams.items():
    tts=lib.evalc(n,g)
    rx=[k for k,(a,b,_) in enumerate(g) if 0 in (a,b)]; ry=[k for k,(a,b,_) in enumerate(g) if 1 in (a,b)]
    both=[k for k in rx if k in ry]
    best=None
    for c in (0,1):
        img,_=restrict_fam(tts,n,{0:c,1:c}); img=[norm(x,4) for x in img]
        triv=lambda x: x==0 or x in iv4
        deg=[k for k,(a,b,op) in enumerate(g) if triv(img[n+k]) or img[n+k]==img[a] or img[n+k]==img[b]]
        direct=set(rx)|set(ry); casc=[k for k in deg if k not in direct]
        r=(len(deg),len(casc))
        if best is None or r[0]>best[0]: best=r
    key=(len(both),len(rx)-len(both),len(ry)-len(both))
    P[(key,best)]+=1
print('fan-out (gates reading both x,y ; x-only readers ; y-only readers) | best tie: (degenerate gates, degenerate beyond direct readers): count')
for k,v in sorted(P.items()): print(' ',k,v)
