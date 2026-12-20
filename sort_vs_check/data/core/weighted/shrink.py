"""local SAT resynthesis on SORT(3,2): remove a window of k consecutive gates, re-solve with k-1 free
gate slots while all other gates keep their truth tables (their wiring is free). usage: shrink.py seed T k"""
import sys, time, random, json
sys.path.insert(0,'../crazy')
import lib
from common import *
seed,T,k=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); rnd=random.Random(seed)
w=2; m=nv(w); outs=sort_outs(w)
d=json.load(open('../../machine/circuits/sort_3_2.json')); perm=[(i%w)*3+i//w for i in range(m)]
g=[(perm[a] if a<m else a, perm[b] if b<m else b, tt) for a,b,tt in d['gates']]
cur=[t for t in eval_gates(m,g)[m:]]           # gate tts in topological order
def ok(tts): return has_sort(family(tts,m),w)
assert ok(cur)
best=list(cur); found={}
t0=time.time()
while time.time()-t0<T:
    r=len(cur); i=rnd.randrange(0,r-k+1)
    keep=cur[:i]+cur[i+k:]
    fixed={}
    for j,t in enumerate(cur[:i]): fixed[m+j]=norm(t,m)
    for j,t in enumerate(cur[i+k:]): fixed[m+i+k-1+j]=norm(t,m)
    res,st=lib.synth(m,r-1,outs,count=1,tlimit=60,distinct=True,used=True,fixed=fixed)
    if res:
        gates,fam,oi=res[0]; tts=lib.evalc(m,gates)[m:]
        assert ok(tts) and len(family(tts,m))==r-1
        cur=tts; print(f'{time.time()-t0:.0f}s shrink to {r-1} (window {i})',flush=True)
        save(f'shrink_{seed}_{r-1}',(gates,family(tts,m)))
    else: print(f'{time.time()-t0:.0f}s no ({i},{st})',flush=True)
print('final',len(cur))
