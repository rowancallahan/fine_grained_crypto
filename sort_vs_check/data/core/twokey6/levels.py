"""degenerate gates under the tie a_j=b_j=c for every level j (0 top) on the stored SORT(2,3) circuits."""
import pickle,glob; from tk import *
from an import restrict_fam
from collections import Counter
fams={}
for fn in glob.glob('/tmp/claude-0/s/601994350410/scratchpad/sort23_*.pkl'): fams.update(pickle.load(open(fn,'rb')))
n=6; iv4=set(lib.invars(4))
triv=lambda x: x==0 or x in iv4
ROW=Counter(); BEST=Counter(); RULE=Counter(); CONSTBOTH=Counter()
for f,g in fams.items():
    tts=lib.evalc(n,g); per=[]
    for j in range(3):
        xa,xb=2*j,2*j+1
        rd=[k for k,(a,b,_) in enumerate(g) if a in (xa,xb) or b in (xa,xb)]
        both=[k for k,(a,b,_) in enumerate(g) if {a,b}=={xa,xb}]
        best=0
        for c in (0,1):
            img,_=restrict_fam(tts,n,{xa:c,xb:c}); img=[norm(x,4) for x in img]
            deg=sum(1 for k,(a,b,op) in enumerate(g) if triv(img[n+k]) or img[n+k]==img[a] or img[n+k]==img[b])
            best=max(best,deg)
        per.append((len(rd),best,len(both)))
    ROW[tuple(per)]+=1
    BEST[max(p[1] for p in per)]+=1
    # rules: first-read level (level of the earliest gate reading any pair), max-fanout level
    first=min(range(3),key=lambda j: min(k for k,(a,b,_) in enumerate(g) if a in (2*j,2*j+1) or b in (2*j,2*j+1)))
    mf=max(range(3),key=lambda j: per[j][0])
    RULE[('top',per[0][1]),('first-read',per[first][1]),('max-fanout',per[mf][1]),('mid',per[1][1])]+=1
print('max over levels of degenerate count:',sorted(BEST.items()))
print('per level (r_j, degenerate_j, both-fed_j) for j=top,mid,bottom: most common')
for k,v in ROW.most_common(15): print(' ',k,v)
mins={}
for k,v in RULE.items():
    for name,val in k: mins.setdefault(name,Counter())[val]+=v
for name,cn in mins.items(): print('rule',name,sorted(cn.items()))
r4=sum(v for k,v in ROW.items() if any(p[0]>=4 for p in k)); print('families with some level r_j>=4:',r4,'of',sum(ROW.values()))
