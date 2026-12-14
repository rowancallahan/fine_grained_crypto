import sys, json, time, itertools, collections
sys.path.insert(0,'.')
import satenum as SE

def eval_circuit(c):
    n,w=c['n'],c['w']; N=n*w; R=1<<N; full=(1<<R)-1
    tt=[sum(((x>>p)&1)<<x for x in range(R)) for p in range(N)]
    for j,k,f in c['gates']:
        a,b=tt[j],tt[k]; na,nb=full^a,full^b
        v=0
        if f[0]: v|=na&nb
        if f[1]: v|=na&b
        if f[2]: v|=a&nb
        if f[3]: v|=a&b
        tt.append(v)
    return tt,full

def tab(fn,n,w):
    N=n*w
    return sum(fn(SE.keyvals(x,n,w))<<x for x in range(1<<N))

FUN=[tuple(((f>>(3-i))&1) for i in range(4)) for f in range(16)]  # f00,f01,f10,f11
def apply(f,a,b,full):
    na,nb=full^a,full^b; v=0
    if f[0]: v|=na&nb
    if f[1]: v|=na&b
    if f[2]: v|=a&nb
    if f[3]: v|=a&b
    return v

def one_extra(src,T,full):
    L=list(src)
    for a,b in itertools.combinations(L,2):
        for f in FUN:
            if apply(f,a,b,full)==T: return True
    return False

def min_extra(src,T,full,cap=2):
    S=set(src)
    if T in S or (full^T) in S: return 0
    if one_extra(S,T,full): return 1
    if cap>=2:
        L=list(S); new=set()
        for a,b in itertools.combinations(L,2):
            for f in FUN: new.add(apply(f,a,b,full))
        new-=S
        for g in new:
            for a in L:
                for f in FUN:
                    if apply(f,a,g,full)==T: return 2
    return 3  # means >2

def analyze(c):
    n,w=c['n'],c['w']; N=n*w
    tt,full=eval_circuit(c)
    T=tab(lambda k: int(k==sorted(k)),n,w)
    cmp_=[tab((lambda i,j: lambda k:int(k[i]<=k[j]))(i,j),n,w) for i in range(n) for j in range(n) if i!=j]
    gates=tt[N:]
    can=lambda t:min(t,full^t)
    has_sorted=any(t in (T,full^T) for t in gates)
    has_cmp=any(t in cmp_ or (full^t) in cmp_ for t in gates)
    # check also over output-adjacent: all wires incl. inputs for comparision (n/a for w=1 inputs trivial)
    ex=min_extra(tt,T,full)
    return has_sorted,has_cmp,ex,tuple(sorted(can(t) for t in gates)),frozenset(can(t) for t in gates)

if __name__=='__main__':
    n,w,s,mode,maxn=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],int(sys.argv[5])
    seen={}; total=0; exhausted=False; t0=time.time(); circs=[]
    for c in SE.enumerate_circuits('sort',n,w,s,mode=mode,maxn=100000,tlimit=int(sys.argv[7]) if len(sys.argv)>7 else 100):
        if c is None: exhausted=True; break
        total+=1
        if mode=='struct': circs.append(c)
        r=analyze(c)
        if r[4] not in seen:
            seen[r[4]]=r
            if mode=='func' and len(seen)>=int(sys.argv[6] if len(sys.argv)>6 else 200): break
    R=list(seen.values()); m=len(R)
    ex=collections.Counter(r[2] for r in R)
    out=dict(n=n,w=w,s=s,mode=mode,enumerated=total,exhausted=exhausted,distinct=m,time=round(time.time()-t0,1),
      frac_sorted=sum(r[0] for r in R)/m, frac_cmp=sum(r[1] for r in R)/m,
      extra_dist={str(k):v for k,v in sorted(ex.items())}, distinct_multisets=len(set(r[3] for r in R)))
    print(json.dumps(out))
    if mode=='struct': json.dump(circs,open(f'circs_{n}_{w}_{s}.json','w'))
