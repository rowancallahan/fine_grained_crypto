# window resynthesis of a B2 checker circuit; usage: n w secs K maxin seed
import sys, json, time
from circ import Circ, verify
from resynth import resynth
n,w=int(sys.argv[1]),int(sys.argv[2]); secs=float(sys.argv[3]); K,mi,seed=map(int,sys.argv[4:7])
f=f'circuits/check_{n}_{w}.json'
c=Circ.from_json(json.load(open(f))); s0=c.size
d=resynth(c,'check',n,w,K=K,maxin=mi,timeout=30,tries=10**6,seed=seed,deadline=time.time()+secs)
print('RESULT',n,w,K,mi,seed,s0,'->',d.size,flush=True)
if d.size<s0:
    verify(d,'check',n,w)
    json.dump(d.to_json('check',n,w),open(f'runs/check_rs_new_{n}_{w}_{d.size}_{seed}.json','w'))
