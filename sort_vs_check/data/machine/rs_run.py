import sys, json, time
from circ import Circ, verify
from resynth import resynth
n=int(sys.argv[1]); secs=float(sys.argv[2]); K=int(sys.argv[3]); mi=int(sys.argv[4]); seed=int(sys.argv[5])
f=f'circuits/sort_{n}_1.json'
c=Circ.from_json(json.load(open(f))); s0=c.size
d=resynth(c,'sort',n,1,K=K,maxin=mi,timeout=30,tries=10**6,seed=seed,log=lambda m:print(m,flush=True),deadline=time.time()+secs)
print('RESULT',n,K,mi,seed,s0,'->',d.size,flush=True)
if d.size<s0:
    verify(d,'sort',n,1)
    json.dump(d.to_json('sort',n,1),open(f'runs/sort1/new_{n}_{d.size}_{seed}.json','w'))
