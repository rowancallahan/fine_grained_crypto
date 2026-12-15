import itertools, random, sys
pts=list(itertools.product([0,1],repeat=4))
def tt(f): return sum(f(*p)<<i for i,p in enumerate(pts))
FULL=(1<<16)-1
T=tt(lambda t,a,b,e:t); A=tt(lambda t,a,b,e:a);B=tt(lambda t,a,b,e:b);E=tt(lambda t,a,b,e:e)
atoms={0,FULL,T,A,B,E}
R=lambda f: tt(lambda t,a,b,e:f(a,b,e))
cnt=lambda a,b,e:a+b+e
def restrict(f):
    r=0
    for i,p in enumerate(pts):
        r|=((f>>pts.index((0,)+p[1:]))&1)<<i
    return r
def nandf(x,y): return FULL&~(x&y)
rho_pts=[i for i,p in enumerate(pts) if p[0]==1]  # use t=1 points to read rho funcs
def run(seed):
    rnd=random.Random(seed)
    pool={}  # func->(x,y)
    def add(x,y):
        r=nandf(x,y)
        if r not in atoms and r not in pool: pool[r]=(x,y)
        return r
    n1=add(A,B); ab=add(n1,n1); nnm=add(ab,E); nm=add(nnm,nnm)
    rhoatoms=[A,B,E,FULL]
    k=rnd.randint(20,45)
    for _ in range(k):
        cand=list(pool)+rhoatoms
        add(rnd.choice(cand),rnd.choice(cand))
    # all pool funcs are t-independent
    c=nandf(T,nm); d=nandf(T,nnm); mo=nandf(c,c)
    cands=list(pool)+rhoatoms
    best=None
    sel=[]
    for r in (1,2,3):
        out0=R(lambda a,b,e:cnt(a,b,e)>=4-r)
        er=R(lambda a,b,e:cnt(a,b,e)==3-r)
        nmask=R(lambda a,b,e:cnt(a,b,e)!=3)
        out1=out0|er
        opts=[]
        for s in cands:
            for z in cands:
                for y in cands:
                    t0=(~s|( ~y & z))&FULL
                    if t0!=out0: continue
                    if ((~s|z)&nmask)!=(out1&nmask): continue
                    opts.append((s,y,z))
        if not opts: return None
        sel.append(opts)
    for _ in range(30):
        S=dict(pool); 
        def addm(x,y):
            r=nandf(x,y)
            if r not in atoms: S[r]=(x,y)
            return r
        S[c]=(T,nm);S[d]=(T,nnm);S[mo]=(c,c)
        outs=[mo]
        for opts in sel:
            s,y,z=rnd.choice(opts)
            g=addm(d,y); h=addm(g,z); o=addm(s,h); outs.append(o)
        live=set(); st=list(outs)
        while st:
            f=st.pop()
            if f in atoms or f in live: continue
            live.add(f); x,y=S[f]; st+=[x,y]
        NF=len(live); img={restrict(f) for f in live}-atoms
        dr=NF-len(img)
        if best is None or dr<best[0]: best=(dr,NF,sum(1 for f in live if restrict(f) in atoms),live,dict(S),list(outs))
    return best
import time;t0=time.time()
res=[]
lo=None
for sd in range(int(sys.argv[1]),int(sys.argv[2])):
    if time.time()-t0>90: break
    r=run(sd)
    if r and (lo is None or r[0]<lo[0]): lo=r; print(sd,r[:3],flush=True)

