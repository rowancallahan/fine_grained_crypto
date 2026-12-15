import json, itertools, random
from math import comb
D='/home/user/fine_grained_crypto/sort_vs_check/data/'
VIEWS=['V01','V23','V02','V13','V03','V12']
def masks(nv, N):
    # bit-sliced input masks over N=2^nv points; var j = bit j of index
    ms=[]
    for j in range(nv):
        m=0
        for p in range(N):
            if (p>>j)&1: m|=1<<p
        ms.append(m)
    return ms
_mc={}
def inmasks(nv):
    if nv not in _mc: _mc[nv]=masks(nv,1<<nv)
    return _mc[nv]
def evalg(gates, ins, full):
    v=list(ins)
    for a,b,tt in gates:
        x,y=v[a],v[b]; nx,ny=full^x,full^y; r=0
        if tt[0]: r|=nx&ny
        if tt[1]: r|=nx&y
        if tt[2]: r|=x&ny
        if tt[3]: r|=x&y
        v.append(r)
    return v
def circ_ok(c, order=None):
    n=c['n']; N=1<<(2*n); full=(1<<N)-1
    v=evalg(c['gates'], inmasks(2*n), full)
    outs=[v[o] for o in c['outputs']]
    res={}
    for desc in (False,True):
        ok=True
        exp=[0]*(2*n)
        for p in range(N):
            keys=[(((p>>(2*i))&1)<<1)|((p>>(2*i+1))&1) for i in range(n)]
            keys.sort(reverse=desc)
            for i,k in enumerate(keys):
                if k>>1: exp[2*i]|=1<<p
                if k&1: exp[2*i+1]|=1<<p
        if exp==outs: return 'desc' if desc else 'asc'
    return None
def viewmasks(n, view):
    N=1<<n; full=(1<<N)-1; ys=inmasks(n)
    ins=[]
    for i in range(n):
        y=ys[i]
        h,l={'V01':(0,y),'V23':(full,y),'V02':(y,0),'V13':(y,full),'V03':(y,y),'V12':(y,full^y)}[view]
        ins+= [h,l]
    return ins
def analyze(c):
    n=c['n']; gates=c['gates']; N=1<<(2*n); full=(1<<N)-1
    g=evalg(gates, inmasks(2*n), full)
    Nn=1<<n; fv=(1<<Nn)-1
    # classes
    trivg={0,full}|set(g[:2*n])|{full^x for x in g[:2*n]}
    cls={}
    for idx in range(2*n,len(g)):
        m=g[idx]
        if m in trivg: continue
        key=min(m,full^m)
        cls.setdefault(key,idx)
    keys=list(cls); reps=[cls[k] for k in keys]
    U={}; Nm={}
    ys=inmasks(n)
    triv_y={0,fv}|set(ys)|{fv^y for y in ys}
    for V in VIEWS:
        vv=evalg(gates, viewmasks(n,V), fv)
        s=set(); fs=set()
        for ci,r in enumerate(reps):
            m=vv[r]
            if m in triv_y: continue
            s.add(ci); fs.add(min(m,fv^m))
        U[V]=s; Nm[V]=len(fs)
    return dict(S=len(keys),U=U,N=Nm)
def summarize(a):
    U=a['U']; r={'S':a['S'],'U':{V:len(U[V]) for V in VIEWS},'N':a['N']}
    r['pair']={}
    for V,W in itertools.combinations(VIEWS,2):
        r['pair'][V+'|'+W]=(len(U[V]&U[W]),len(U[V]|U[W]))
    r['triple']={ '+'.join(t):len(set().union(*[U[x] for x in t])) for t in itertools.combinations(VIEWS,3)}
    r['all6']=len(set().union(*U.values()))
    return r
