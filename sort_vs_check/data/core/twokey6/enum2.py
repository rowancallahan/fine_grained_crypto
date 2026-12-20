import sys,pickle,time; from tk import *
from collections import Counter
n,o=lib.spec_sort(2,2); out={}
for r,cnt,tl in ((9,10**5,900),(10,3000,600)):
    res,st=lib.synth(n,r,o,count=cnt,tlimit=tl); out[r]=[f for _,f,_ in res]
    print('SORT(2,2) r',r,len(res),st,flush=True)
    H=Counter(); S=Counter()
    for f in out[r]:
        t,b,s=kills(f,2); H[(max(t),min(t))]+=1; S[max(a+b for a,b in s)]+=1
    print('  top kill (best,worst):',sorted(H.items()),' best two-step top loss:',sorted(S.items()),flush=True)
pickle.dump(out,open('/tmp/claude-0/s/601994350410/scratchpad/sort22fams.pkl','wb'))
