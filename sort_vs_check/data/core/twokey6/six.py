"""circuits whose best (j,c) has D exactly 6: which gates, by which rule."""
import pickle,glob; from tk import *
from an import restrict_fam
from collections import Counter
OPN={(0,0,1):'AND',(1,0,0):'A&~B',(0,1,0):'~A&B',(1,1,1):'OR',(1,1,0):'XOR'}
def rules(g,n,j,c):
    tts=lib.evalc(n,g); fix={2*j:c,2*j+1:c}; raw,m=restrict_fam(tts,n,fix); F=(1<<(1<<m))-1
    out=[]
    for k,(a,b,op) in enumerate(g):
        ra,rb=raw[a],raw[b]; why=[]
        if a in fix or b in fix:
            why.append('both-reader' if (a in fix and b in fix) else 'reader-'+OPN[op])
        elif ra in (0,F) or rb in (0,F): why.append('const-parent')
        elif ra==rb or ra==(~rb)&F: why.append('merged-'+OPN[op])
        if why: out.append(why[0])
    return out
def report(circs,n,w,label):
    C=Counter()
    for g in circs:
        best=max((len(rules(g,n,j,c)),j,c) for j in range(w) for c in (0,1))
        if best[0]==6:
            rl=rules(g,n,best[1],best[2])
            C[(best[1],tuple(sorted(Counter(x.split('-')[0] if x.startswith('reader') else x for x in rl).items())))]+=1
    print(label); [print('  level',k[0],dict(k[1]),v) for k,v in C.most_common()]
pool=pickle.load(open('/tmp/claude-0/s/601994350410/scratchpad/weighted/sort22.pkl','rb'))
report([g for g,oi in pool],4,2,'width 2 circuits at exactly 6:')
d=pickle.load(open('/tmp/claude-0/s/601994350410/scratchpad/s23plus1.pkl','rb'))
report(list(d.values()),6,3,'width 3, 18 gates at exactly 6:')
