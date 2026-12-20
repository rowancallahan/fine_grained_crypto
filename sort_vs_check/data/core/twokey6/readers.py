"""reader types of the tied pair (a_j,b_j) per level and constant c; count readers + distinct successors of constant readers."""
import pickle,glob; from tk import *
from an import restrict_fam
from collections import Counter
fams={}
for fn in glob.glob('/tmp/claude-0/s/601994350410/scratchpad/sort23_*.pkl'): fams.update(pickle.load(open(fn,'rb')))
n=6; iv4=set(lib.invars(4)); triv=lambda x: x==0 or x in iv4
XOR=(1,1,0)
def val(op,va,vb): return 0 if (va,vb)==(0,0) else op[{(1,0):0,(0,1):1,(1,1):2}[(va,vb)]]
for j in (0,1,2):
    for c in (0,1):
        T=Counter(); MIN=None; CONF=Counter()
        for f,g in fams.items():
            tts=lib.evalc(n,g); xa,xb=2*j,2*j+1; tied={xa,xb}
            raw,_=restrict_fam(tts,n,{xa:c,xb:c}); img=[norm(x,4) for x in raw]
            rd=[k for k,(a,b,_) in enumerate(g) if a in tied or b in tied]
            const=set()
            ntA=ntX=0
            for k in rd:
                a,b,op=g[k]
                if a in tied and b in tied: const.add(k); continue
                (ntX:=ntX+1) if op==XOR else (ntA:=ntA+1)
                if img[n+k]==0: const.add(k)
            succ={k for k,(a,b,_) in enumerate(g) if k not in rd and ((a-n) in const or (b-n) in const)}
            deg=sum(1 for k,(a,b,op) in enumerate(g) if triv(img[n+k]) or img[n+k]==img[a] or img[n+k]==img[b])
            both=sum(1 for k in rd if g[k][0] in tied and g[k][1] in tied)
            val_=len(rd)+len(succ)
            T[(val_,deg)]+=1
            CONF[(both,ntA,ntX,len(const),len(succ))]+=1
        print(f'level {j} c={c}: (readers+succ-of-constant, actual degenerate):',sorted(T.items()))
        print('   configs (both-readers, AND-type single, XOR-type single, constant readers, their successors) top 6:',CONF.most_common(6))
