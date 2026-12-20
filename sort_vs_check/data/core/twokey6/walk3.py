"""SORT(2,3) families by local resynthesis from the repo 17-gate circuit (k gate tables freed at a time). usage: walk3.py seed T k"""
import sys,random,time,pickle; sys.path.insert(0,'../weighted')
from tk import *
from compose import json2lib
seed,T,k=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); rnd=random.Random(seed)
n,o=lib.spec_sort(2,3)
g0,oi=json2lib('../../machine/circuits/sort_2_3.json')
found={}
def add(g):
    f=fam_of(g,n)
    if len(f)!=len(g) or f in found: return False
    found[f]=g; return True
add(g0); q=list(found); t0=time.time(); it=0
while time.time()-t0<T:
    f=rnd.choice(q); g=found[f]; r=len(g); tts=lib.evalc(n,g)
    free=set(rnd.sample(range(r),k)); fixed={n+i:norm(tts[n+i],n) for i in range(r) if i not in free}
    res,st=lib.synth(n,r,o,count=50,tlimit=20,fixed=fixed)
    for gg,ff,_ in res:
        if add(gg): q.append(fam_of(gg,n))
    it+=1
    if it%10==0: print(it,len(found),round(time.time()-t0),flush=True); pickle.dump(found,open(f'/tmp/claude-0/s/601994350410/scratchpad/sort23_{seed}.pkl','wb'))
pickle.dump(found,open(f'/tmp/claude-0/s/601994350410/scratchpad/sort23_{seed}.pkl','wb')); print('done',len(found))
