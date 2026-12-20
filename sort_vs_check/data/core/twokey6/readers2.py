import pickle,glob; from tk import *
from an import restrict_fam
from collections import Counter
fams={}
for fn in glob.glob('/tmp/claude-0/s/601994350410/scratchpad/sort23_*.pkl'): fams.update(pickle.load(open(fn,'rb')))
n=6; iv4=set(lib.invars(4)); triv=lambda x: x==0 or x in iv4
for j in (0,1,2):
    T=Counter()
    for f,g in fams.items():
        tts=lib.evalc(n,g); xa,xb=2*j,2*j+1; tied={xa,xb}; best=None
        for c in (0,1):
            raw,_=restrict_fam(tts,n,{xa:c,xb:c}); img=[norm(x,4) for x in raw]
            rd={k for k,(a,b,_) in enumerate(g) if a in tied or b in tied}
            C={k for k in range(len(g)) if img[n+k]==0}
            succ={k for k,(a,b,_) in enumerate(g) if (a-n) in C or (b-n) in C}
            D=rd|succ
            deg=sum(1 for k,(a,b,op) in enumerate(g) if triv(img[n+k]) or img[n+k]==img[a] or img[n+k]==img[b])
            r=(len(D),deg,len(rd),len(C))
            if best is None or r>best: best=r
        T[best[:2]]+=1
    print('level',j,'best c: (readers ∪ successors of ALL constant gates, actual degenerate):',sorted(T.items()))
