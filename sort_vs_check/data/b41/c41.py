M=65535
nrm=lambda t:t^M if t&1 else t
nf=12030
vars_=[43690,52428,61680,65280]
cnt={'pairC':0,'beq':0,'bnode':0}
def pairC(u,v):
    cnt['pairC']+=1
    return [nrm(u&v),nrm(u&(v^M)),nrm((u^M)&v),nrm((u^M)&(v^M)),nrm(u^v)]
def allPairs(W):
    r=[]
    for i,u in enumerate(W):
        for v in W[i+1:]: r+=pairC(u,v)
    return r
def memb(c,l):
    # Nat.beq count until found (short-circuit or)
    for i,a in enumerate(l):
        cnt['beq']+=1
        if a==c: return True
    return False
def covBy(x,F): cnt['beq']+=1; return (F&(x^M))==0
def cover(w): return covBy(w,nf) or covBy(w,nf^M) or covBy(w^M,nf) or covBy(w^M,nf^M)
def bnode(W):
    cnt['bnode']+=1
    C=allPairs(W)
    if memb(nf,C): return False
    for w in W:
        if memb(nf^w,C): return False
        if cover(w):
            for c in C:
                if memb(nf,pairC(w,c)): return False
    return True
def goodA(a):
    W=vars_+[a]
    P=allPairs(W)
    if memb(nf,P): return False
    return all(bnode(W+[b]) for b in P)
P0=allPairs(vars_)
assert all(goodA(a) for a in P0)
print(len(P0),cnt, 'cover true frac unknown')
