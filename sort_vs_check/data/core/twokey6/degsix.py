"""DegSix test: D_j(c) = #gates with an input whose restriction is constant, or with two inputs equal/complementary,
after a_j = b_j = c."""
import pickle,glob,sys; from tk import *
from an import restrict_fam
from collections import Counter
def D(g,n,w,j,c):
    tts=lib.evalc(n,g); fix={2*j:c,2*j+1:c}
    raw,m=restrict_fam(tts,n,fix); F=(1<<(1<<m))-1
    cnt=0
    for k,(a,b,op) in enumerate(g):
        ra,rb=raw[a],raw[b]
        if ra in (0,F) or rb in (0,F) or ra==rb or ra==(~rb)&F: cnt+=1
    return cnt
def run(circs,n,w,label):
    MAX=Counter(); PER={j:Counter() for j in range(w)}; low=[]
    for g in circs:
        per=[max(D(g,n,w,j,c) for c in (0,1)) for j in range(w)]
        for j in range(w): PER[j][per[j]]+=1
        MAX[max(per)]+=1
        if max(per)<=5: low.append((len(g),per))
    print(label,'circuits',len(circs),'| max over (j,c):',sorted(MAX.items()),'| min =',min(MAX))
    for j in range(w): print('   level',j,'max_c D:',sorted(PER[j].items()))
    print('   circuits with D<=5 at every (j,c):',len(low),low[:5])
fams={}
for fn in glob.glob('/tmp/claude-0/s/601994350410/scratchpad/sort23_*.pkl'): fams.update(pickle.load(open(fn,'rb')))
run(list(fams.values()),6,3,'width 3, 17 gates:')
pool=pickle.load(open('/tmp/claude-0/s/601994350410/scratchpad/weighted/sort22.pkl','rb'))
run([g for g,oi in pool if len(g)==9],4,2,'width 2, 9 gates:')
run([g for g,oi in pool if len(g)==10],4,2,'width 2, 10 gates:')
