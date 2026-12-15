import pickle, sys, itertools
M=0xFFFF
def proj(i): return sum(1<<x for x in range(16) if (x>>i)&1)
atoms={0,M}|{proj(i) for i in range(4)}|{M^proj(i) for i in range(4)}
def norm(f): return f^M if f&1 else f
triv={norm(a) for a in atoms}
def app(op,u,v):
    r=0
    for x in range(16):
        a=(u>>x)&1;b=(v>>x)&1
        if (op>>(2*a+b))&1: r|=1<<x
    return r
# precompute op tables faster
def app2(op,u,v):
    r=0
    for a in (0,1):
        for b in (0,1):
            if (op>>(2*a+b))&1:
                ua=u if a else M^u
                vb=v if b else M^v
                r|=ua&vb
    return r
b,c,a,t=[proj(i) for i in range(4)]
AND3=a&b&c; OR3=a|b|c; MAJ=(a&b)|(a&c)|(b&c)
o1=(t&b&c)|(~t&M&AND3); o2=(t&(b|c))|((M^t)&MAJ); o3=(t&a)|((M^t)&OR3)
O={norm(o1),norm(o2),norm(o3)}
Fs=pickle.load(open('fam3_6.pkl','rb'))
def low(f): return f&0xFF
def n3(f):
    f&=0xFF
    return f^0xFF if f&1 else f
triv3={n3(x) for x in atoms}  # includes 0 
def run(F,K=7,verbose=False):
    allowed=set(F)|triv3
    cnt=0
    seen=set()
    def succ(fam):
        w=sorted(set(atoms)|set(fam)|{M^f for f in fam})
        out=set()
        for i,u in enumerate(w):
            for v in w[i:]:
                for op in range(16):
                    cc=norm(app2(op,u,v))
                    if cc in triv or cc in fam: continue
                    if n3(cc) in allowed: out.add(cc)
        return out
    level={frozenset()}
    sols=[]
    for k in range(K):
        new=set()
        for fam in level:
            for cc in succ(fam):
                f2=fam|{cc}
                if len(O-f2)<=K-k-1: new.add(f2)
        level=new
        print(' size',k+1,len(level),flush=True)
    return [f for f in level if O<=f]
for i,F in enumerate(Fs):
    print('F',i,sorted(F),flush=True)
    s=run(F)
    print(' solutions',len(s))
