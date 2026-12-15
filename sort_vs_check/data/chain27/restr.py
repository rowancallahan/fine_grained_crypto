import itertools
n=3; M=255
def proj(i): return sum(1<<x for x in range(8) if (x>>i)&1)
atoms={0,M,proj(0),proj(1),proj(2),M^proj(0),M^proj(1),M^proj(2)}
def norm(f): return f^M if f&1 else f
triv={norm(a) for a in atoms}
def app(op,u,v):
    r=0
    for x in range(8):
        a=(u>>x)&1;b=(v>>x)&1
        if (op>>(2*a+b))&1: r|=1<<x
    return r
def succ(fam):
    w=sorted(set(atoms)|set(fam)|{M^f for f in fam})
    out=set()
    for u in w:
        for v in w:
            if u<=v:
                for op in range(16):
                    c=norm(app(op,u,v))
                    if c not in triv and c not in fam: out.add(c)
    return out
def minfam(targets,maxK=8):
    T={norm(t) for t in targets}-triv
    for K in range(len(T),maxK+1):
        level={frozenset()}
        for k in range(K):
            new=set()
            for fam in level:
                for c in succ(fam):
                    f2=fam|{c}
                    if len(T-f2)<=K-k-1: new.add(f2)
            level=new
        res=[f for f in level if T<=f]
        if res: return K,res
    return None,[]
# 4-var outputs restricted: build as function of (z0,z1,z2,z3) = (b,c,a,t)
def F(b,c,a,t):
    if t: return [b&c, b|c, a]
    return [a&b&c, (a&b)|(a&c)|(b&c), a|b|c]
def restrict(var,val):
    # return 3-var tables over remaining 3 vars (in order)
    rem=[i for i in range(4) if i!=var]
    outs=[]
    for o in range(3):
        tab=0
        for x in range(8):
            z=[0]*4; z[var]=val
            for j,i in enumerate(rem): z[i]=(x>>j)&1
            if F(*z)[o]: tab|=1<<x
        outs.append(tab)
    return outs
if __name__=="__main__":
    for var in range(4):
        for val in (0,1):
            o=restrict(var,val)
            K,res=minfam(o)
            print('var',var,'val',val,[format(x,'08b') for x in o],'min',K,len(res),flush=True)
