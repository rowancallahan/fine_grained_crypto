"""the 134 top-tie families with readers ∪ succ(constant) = 5: structure of the sixth (merged-input) gate."""
import pickle,glob; from tk import *
from an import restrict_fam
from collections import Counter
fams={}
for fn in glob.glob('/tmp/claude-0/s/601994350410/scratchpad/sort23_*.pkl'): fams.update(pickle.load(open(fn,'rb')))
n=6; iv4=set(lib.invars(4)); triv=lambda x: x==0 or x in iv4; XOR=(1,1,0)
OPN={(0,0,1):'AND',(1,0,0):'A&~B',(0,1,0):'~A&B',(1,1,1):'OR',(1,1,0):'XOR'}
T=Counter(); tot=0
for f,g in fams.items():
    tts=lib.evalc(n,g); bestc=None
    for c in (0,1):
        raw,_=restrict_fam(tts,n,{0:c,1:c}); img=[norm(x,4) for x in raw]
        rd={k for k,(a,b,_) in enumerate(g) if a in (0,1) or b in (0,1)}
        C={k for k in range(len(g)) if img[n+k]==0}
        succ={k for k,(a,b,_) in enumerate(g) if (a-n) in C or (b-n) in C}
        if len(rd|succ)>=6: bestc=None; break
        bestc=(c,img,rd,succ)
    if bestc is None: continue
    tot+=1; c,img,rd,succ=bestc
    both=sum(1 for k in rd if g[k][0] in (0,1) and g[k][1] in (0,1))
    for k,(a,b,op) in enumerate(g):
        if k in rd or k in succ: continue
        if img[n+k]==img[a] or img[n+k]==img[b] or triv(img[n+k]):
            if img[a]==img[b]:
                ka,kb=a-n,b-n
                desc=[]
                for q in (ka,kb):
                    if q<0: desc.append('input'); continue
                    qa,qb,qop=g[q]
                    lit=[x for x in (qa,qb) if x in (0,1)]
                    desc.append(('mask(%s)'%('a0' if lit[0]==0 else 'b0') if lit and qop==XOR else ('top-reader-'+OPN[qop] if lit else 'other')))
                T[(both,OPN[op],tuple(sorted(desc)))]+=1
            else: T[(both,'absorbing-other',())]+=1
print('families:',tot)
print('(both-readers, op of the extra gate, its two inputs): count')
for k,v in T.most_common(): print(' ',k,v)
