import sys,time,collections
sys.path.insert(0,'.'); sys.path.insert(0,'width')
from nandsat import *
def fan(n,w,gates):
    N=n*w; R=1<<N; full=(1<<R)-1
    ins=[sum(((x>>p)&1)<<x for x in range(R)) for p in range(N)]
    val=list(ins)
    for a,b in gates: val.append(full^(val[a]&val[b]))
    atoms={0,full}|set(ins)
    r=[]
    for p in range(N):
        r.append(len({val[N+i] for i,(a,b) in enumerate(gates) if p in (a,b) and val[N+i] not in atoms}))
    return r
n,w,s,lim=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
N,W,S,G,cl=build('sort',n,w,s); nh=len(targets('sort',n,w))
sol=Solver(name='cadical153',bootstrap_with=cl); t0=time.time(); cnt=0; hist=collections.Counter(); mn=99; ex=None
while time.time()-t0<lim and sol.solve():
    m=set(l for l in sol.get_model() if l>0); gates,outs=decode(m,N,W,S,G,nh)
    f=fan(n,w,gates); cnt+=1; hist[min(f)]+=1
    if min(f)<mn: mn=min(f); ex=(gates,outs,f)
    sol.add_clause([-S[N+gi,j,k] for gi,(j,k) in enumerate(gates)])
print(n,w,s,'sols',cnt,'minfan hist',dict(hist),'ex',ex,'time',round(time.time()-t0))
