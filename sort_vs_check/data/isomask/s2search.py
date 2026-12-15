"""Search for an S2-level family (top0 := 0; vars x=top1(2), y=top2(4), lows 1,3,5) containing the sorter outputs
and meeting the IsolatedMask hypotheses (Lean-exact, via thinmask): exists g (nonsym, H_g), |KSet| = 3,
Masked t' false (S2|t:=0), NOT TwoKill t' false (S2|t:=0).  Local search on gate lists over vars 1..5."""
import sys, random, itertools
import numpy as np
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/cell33')
import thinmask as tm
V=6; ctx=tm.Ctx(V); X=ctx.X; FULL=ctx.one
idx=ctx.idx
keys=[((idx>>(V-1-(2*i)))&1)*2+((idx>>(V-2-2*i))&1) for i in range(3)]
keys[0]=keys[0]&1   # top0 := 0
ks=np.sort(np.stack(keys),axis=0)
TG=[((ks[i]>>(1-j))&1).astype(np.uint8) for i in range(3) for j in range(2)]
OPS=list(itertools.product((0,1),repeat=4))
def ap(o,a,b):
    r=np.zeros_like(a)
    for k,(p,q) in enumerate(((0,0),(0,1),(1,0),(1,1))):
        if o[k]: r|=((a==p)&(b==q)).astype(np.uint8)
    return r
INV=[1,2,3,4,5]
def evalc(gs):
    v=[X[i] for i in INV]
    for o,a,b in gs: v.append(ap(o,v[a],v[b]))
    return v
x,y=2,4
def check(gs, full=False):
    v=evalc(gs); S2=list({f.tobytes():f for f in v}.values())
    bys={f.tobytes() for f in S2}
    miss=sum(1 for t in TG if t.tobytes() not in bys and not ctx.isTriv(t) and not (t==0).all())
    twovar={ctx.nm(f) for f in S2 if not ctx.isTriv(f) and tm.two_var_only(ctx,f,x,y)}
    kbad=abs(len(twovar)-2)
    symnt={}
    for h in S2:
        if not ctx.isTriv(h) and tm.sym2(ctx,h,x,y): symnt.setdefault(ctx.nm(h),h)
    best=60
    for t,tq in ((x,y),(y,x)):
        gok=0
        for g in S2:
            if ctx.isTriv(g) or tm.sym2(ctx,g,x,y): continue
            if len({ctx.nm(g)}|twovar)!=3: continue
            good=True
            for cc in (0,1):
                gc=g[ctx.sub(t,cc)]
                if ctx.isTriv(gc): continue
                if ctx.nm(gc) not in {ctx.nm(hh[ctx.sub(t,cc)]) for hh in symnt.values()}: good=False; break
            if good: gok=1; break
        S3=tm.image(ctx,S2,[(t,0)])
        mk=bool(tm.masked(ctx,tq,0,S3))
        # TwoKill (as in thinmask)
        allcls={}
        for f in S3:
            if not ctx.isTriv(f): allcls.setdefault(ctx.nm(f),f)
        indepn={k for k,f in allcls.items() if not ctx.dep(f,tq)}
        grp={}
        for k,f in allcls.items():
            im=f[ctx.sub(tq,0)]; grp.setdefault(None if ctx.isTriv(im) else ctx.nm(im),[]).append(k)
        Cc=[]
        for k,f in allcls.items():
            if not ctx.dep(f,tq): continue
            im=f[ctx.sub(tq,0)]; key_=None if ctx.isTriv(im) else ctx.nm(im)
            if key_ is None or len(grp[key_])>=2: Cc.append((k,key_))
        tk = len(Cc)>=3 or (len(Cc)==2 and all(g_ is None or any(m_ not in (Cc[0][0],Cc[1][0]) for m_ in grp[g_]) for k_,g_ in Cc))
        sc=(0 if gok else 20)+(0 if mk else 10)+(8 if tk else 0)+max(0,len(Cc)-1)
        best=min(best,sc)
        if full: print(' t',t,'g_ok',gok,'masked',mk,'twokill',tk,'collapsing',len(Cc))
    return miss*100+kbad*30+best, miss, kbad, best
random.seed(int(sys.argv[1])); n=int(sys.argv[2]); iters=int(sys.argv[3]) if len(sys.argv)>3 else 6000
def sorter_core():
    gs=[]
    def g(o,a,b): gs.append((o,a,b)); return 5+len(gs)-1
    # input indices into v: 0->var1(i1),1->var2(x),2->var3(a1),3->var4(y),4->var5(b1); key0 top is constant 0
    def cmpex(k1,k2):
        (h1,l1),(h2,l2)=k1,k2
        if h1 is None:   # top 0: k1 > k2 iff h2==0 and l1>l2
            nb=g((1,0,0,0),h2,h2) if False else None
            b=g((0,0,1,0),l1,l2); sw=g((0,0,1,0),b,h2)    # l1&~l2 & ~h2
            lo_h=None; hi_h=h2
            def mux(s_,x_,y_):
                p_=g((0,0,1,0),x_,s_); q_=g((0,0,0,1),s_,y_); return g((0,1,1,1),p_,q_)
            return (None,mux(sw,l1,l2)),(h2,mux(sw,l2,l1))
        a=g((0,0,1,0),h1,h2); e=g((1,0,0,1),h1,h2); b=g((0,0,1,0),l1,l2); c=g((0,0,0,1),e,b); sw=g((0,1,1,1),a,c)
        def mux(s_,x_,y_):
            p_=g((0,0,1,0),x_,s_); q_=g((0,0,0,1),s_,y_); return g((0,1,1,1),p_,q_)
        return (mux(sw,h1,h2),mux(sw,l1,l2)),(mux(sw,h2,h1),mux(sw,l2,l1))
    K=[(None,0),(1,2),(3,4)]
    K[1],K[2]=cmpex(K[1],K[2]); K[0],K[1]=cmpex(K[0],K[1]); K[1],K[2]=cmpex(K[1],K[2])
    return gs
core=sorter_core()
print('core size',len(core),'check',check(core)[:3],flush=True)
bestall=None
for rs in range(4):
    gs=list(core)+[(random.choice(OPS),random.randrange(5+len(core)+k),random.randrange(5+len(core)+k)) for k in range(n)]
    n=len(gs)
    sc=check(gs); temp=5.0
    for it in range(iters):
        k=random.randrange(n); old=gs[k]
        gs[k]=(random.choice(OPS),random.randrange(5+k),random.randrange(5+k))
        s2=check(gs)
        if s2[1]>0: gs[k]=old; continue
        if s2[0]<=sc[0] or random.random()<np.exp((sc[0]-s2[0])/temp): sc=s2
        else: gs[k]=old
        temp=max(0.1,temp*0.999)
        if sc[0]==0: break
    print('restart',rs,'score',sc,flush=True)
    if bestall is None or sc[0]<bestall[0][0]: bestall=(sc,list(gs))
    if sc[0]==0: break
print('BEST',bestall[0]); check(bestall[1],full=True); print(bestall[1])
