import pickle,glob; from tk import *
from an import restrict_fam
fams={}
for fn in glob.glob('/tmp/claude-0/s/601994350410/scratchpad/sort23_*.pkl'): fams.update(pickle.load(open(fn,'rb')))
n=6; iv4=set(lib.invars(4)); names=['a0','b0','a1','b1','a2','b2']
OPN={(0,0,1):'AND',(1,0,0):'A&~B',(0,1,0):'~A&B',(1,1,1):'OR',(1,1,0):'XOR'}
shown=0
for f,g in sorted(fams.items(),key=lambda kv: str(kv[1])):
    tts=lib.evalc(n,g); best=0
    for c in (0,1):
        raw,_=restrict_fam(tts,n,{0:c,1:c}); img=[norm(x,4) for x in raw]
        rd={k for k,(a,b,_) in enumerate(g) if a in (0,1) or b in (0,1)}
        C={k for k in range(len(g)) if img[n+k]==0}
        succ={k for k,(a,b,_) in enumerate(g) if (a-n) in C or (b-n) in C}
        best=max(best,len(rd|succ))
    if best==5:
        nm=lambda x: names[x] if x<n else 'g%d'%(x-n)
        print('example (top tie: readers ∪ successors of constant = 5, actual degenerate 6):')
        for k,(a,b,op) in enumerate(g): print('  g%d = %s(%s, %s)'%(k,OPN[op],nm(a),nm(b)))
        shown+=1
        if shown==1: break
