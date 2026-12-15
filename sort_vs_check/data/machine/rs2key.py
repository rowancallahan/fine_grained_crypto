import sys, json, time
from circ import simplify, verify
import programs as P
from resynth import resynth
w=int(sys.argv[1]); secs=float(sys.argv[2])
M=P.Machine(2,w); P.cmpx_tie(M,0,1); c=simplify(M.sorted_out()); s0=c.size
t_end=time.time()+secs; seed=0
while time.time()<t_end:
    d=resynth(c,'sort',2,w,K=12,maxin=10,tries=80,timeout=30,seed=seed,deadline=t_end); seed+=1
    if d.size<c.size: c=d; print('improved',w,c.size,flush=True); json.dump(c.to_json('sort',2,w),open(f'runs/twokey_{w}_{c.size}.json','w'))
print(json.dumps({'w':w,'start':s0,'end':c.size,'secs':secs}),flush=True)
