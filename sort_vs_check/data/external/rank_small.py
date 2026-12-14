import itertools, sys
from fractions import Fraction
def rank_mod(M,p):
    M=[r[:] for r in M]; rk=0; rows=len(M); cols=len(M[0])
    for c in range(cols):
        piv=None
        for r in range(rk,rows):
            if M[r][c]%p: piv=r;break
        if piv is None: continue
        M[rk],M[piv]=M[piv],M[rk]
        inv=pow(M[rk][c],-1,p)
        M[rk]=[(x*inv)%p for x in M[rk]]
        for r in range(rows):
            if r!=rk and M[r][c]%p:
                f=M[r][c]; M[r]=[(a-f*b)%p for a,b in zip(M[r],M[rk])]
        rk+=1
    return rk
def rank_Q(M):
    M=[[Fraction(x) for x in r] for r in M]; rk=0
    for c in range(len(M[0])):
        piv=next((r for r in range(rk,len(M)) if M[r][c]!=0),None)
        if piv is None: continue
        M[rk],M[piv]=M[piv],M[rk]
        for r in range(len(M)):
            if r!=rk and M[r][c]!=0:
                f=M[r][c]/M[rk][c]; M[r]=[a-f*b for a,b in zip(M[r],M[rk])]
        rk+=1
    return rk
def run(nw,k):
    n=nw*k
    def D(x):
        ws=[(x>>(k*i))&((1<<k)-1) for i in range(nw)]
        return int(len(set(ws))==nw)
    res={}
    for r in range(1,n):
        for S in itertools.combinations(range(n),r):
            T=[i for i in range(n) if i not in S]
            M=[[0]*(1<<len(T)) for _ in range(1<<len(S))]
            for x in range(1<<n):
                a=sum(((x>>S[j])&1)<<j for j in range(len(S)))
                b=sum(((x>>T[j])&1)<<j for j in range(len(T)))
                M[a][b]=D(x)
            res[S]=(rank_Q(M),rank_mod(M,2),rank_mod(M,3))
    return res
for nw,k in [(2,2),(3,1),(4,1),(3,2)]:
    r=run(nw,k); n=nw*k
    print(nw,k,"n bits",n,"max Q/2/3 ranks:",max(v[0] for v in r.values()),max(v[1] for v in r.values()),max(v[2] for v in r.values()))
    for S,v in sorted(r.items(),key=lambda kv:-kv[1][0])[:3]: print("  ",S,v)
    if nw==2: 
        print("  word-cut",r.get((0,1)))
