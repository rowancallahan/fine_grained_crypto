import sys
n=3; N=1<<n; M=(1<<N)-1
def proj(i): return sum(1<<x for x in range(N) if (x>>i)&1)
V=[proj(i) for i in range(n)]
def norm(f): return f^M if f&1 else f
triv={norm(a) for a in [0,M]+V+[M^v for v in V]}
def cands(L):
    base=V+list(L); out=set()
    for i in range(len(base)):
        for j in range(i+1,len(base)):
            u,v=base[i],base[j]
            for su in (0,M):
                for sv in (0,M):
                    out.add(norm((u^su)&(v^sv)))
            out.add(norm(u^v))
    return {c for c in out if c not in triv and c not in L}
AND3=V[0]&V[1]&V[2]; OR3=V[0]|V[1]|V[2]; MAJ=(V[0]&V[1])|(V[0]&V[2])|(V[1]&V[2])
T={norm(AND3),norm(OR3),norm(MAJ)}
K=6
canon=int(sys.argv[1])
level=[()]; tot=0
for k in range(K):
    new=[]
    for L in level:
        cs=cands(L)
        prevc=cands(L[:-1]) if L else set()
        for c in cs:
            if canon and L and c in prevc and not (L[-1]<c): continue
            L2=L+(c,)
            if len(T-set(L2))<=K-k-1: new.append(L2)
    level=new; tot+=len(level)
    print(k+1,len(level),flush=True)
print('total',tot, 'finals',len({frozenset(l) for l in level if T<=set(l)}))
