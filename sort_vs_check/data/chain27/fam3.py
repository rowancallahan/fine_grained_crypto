import itertools, sys, pickle
# 3-var functions as 8-bit truth tables; index x = bits (x0,x1,x2) of input
n=3; M=(1<<(1<<n))-1
def proj(i):
    return sum(1<<x for x in range(8) if (x>>i)&1)
atoms={0,M,proj(0),proj(1),proj(2),M^proj(0),M^proj(1),M^proj(2)}
def norm(f): return f^M if f&1 else f
triv={norm(a) for a in atoms}
ops=[]
for tt in range(16):
    ops.append(tt)
def app(op,u,v):
    r=0
    for x in range(8):
        a=(u>>x)&1;b=(v>>x)&1
        if (op>>(2*a+b))&1: r|=1<<x
    return r
def succ(fam):
    wires=set(atoms)|set(fam)|{M^f for f in fam}
    out=set()
    w=sorted(wires)
    for u in w:
        for v in w:
            if u<=v:
                for op in ops:
                    c=norm(app(op,u,v))
                    if c not in triv and c not in fam: out.add(c)
    return out
AND3=proj(0)&proj(1)&proj(2); OR3=proj(0)|proj(1)|proj(2)
MAJ=(proj(0)&proj(1))|(proj(0)&proj(2))|(proj(1)&proj(2))
T={norm(AND3),norm(MAJ),norm(OR3)}
K=int(sys.argv[1])
level={frozenset()}
for k in range(K):
    new=set()
    for fam in level:
        miss=len(T-fam)
        if miss>K-k: continue
        for c in succ(fam):
            f2=fam|{c}
            if len(T-f2)<=K-k-1: new.add(f2)
    level=new
    print(k+1,len(level),flush=True)
res=[f for f in level if T<=f]
print(len(res))
pickle.dump(res,open(f'fam3_{K}.pkl','wb'))
