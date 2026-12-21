"""non-optimal SORT(2,4) circuits: resynthesise a window of k gates of a repo 24/25-gate circuit with k+e slots.
usage: grow4.py e k T seed"""
import sys,random,time,json,pickle; sys.path.insert(0,'../crazy')
import lib
e,k,T,seed=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]); rnd=random.Random(seed)
n=8; R=1<<n; F=(1<<R)-1
def tables(gl):
    v=[sum(1<<r for r in range(R) if (r>>i)&1) for i in range(n)]
    for a,b,tt in gl:
        x,y=v[a],v[b]; t=0
        for va in (0,1):
            for vb in (0,1):
                if (tt>>(2*va+vb))&1: t|=(x if va else F^x)&(y if vb else F^y)
        v.append(t)
    return v[n:]
norm=lambda t: F^t if t&1 else t
bases=[json.load(open('circuits/repo2/%s.json'%f))['circuits'][0] for f in ('machine_4','newupper_4','lsb_4')]
_,o=lib.spec_sort(2,4); out=[]; t0=time.time()
while time.time()-t0<T:
    gl=rnd.choice(bases); tts=tables(gl); r=len(gl); i=rnd.randrange(0,r-k+1)
    fixed={}
    for jx,t in enumerate(tts[:i]): fixed[n+jx]=norm(t)
    for jx,t in enumerate(tts[i+k:]): fixed[n+i+k+e+jx]=norm(t)
    res,st=lib.synth(n,r+e,o,count=3,tlimit=30,distinct=True,used=True,fixed=fixed)
    for gg,ff,_ in res: out.append([[a,b,(op[1]<<1)|(op[0]<<2)|(op[2]<<3)] for a,b,op in gg])
    print(len(out),round(time.time()-t0),flush=True)
json.dump({'n':8,'w':4,'circuits':out},open('circuits/w4_grow_e%d_k%d_s%d.json'%(e,k,seed),'w'))
