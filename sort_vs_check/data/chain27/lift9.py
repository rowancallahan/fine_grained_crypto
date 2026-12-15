import sys,time
from lift4lib import *
def sub3(f,var,val):
    rem=[i for i in range(4) if i!=var]
    r=0
    for x in range(8):
        z=[0]*4; z[var]=val
        for j,i in enumerate(rem): z[i]=(x>>j)&1
        idx=sum(z[i]<<i for i in range(4))
        if (f>>idx)&1: r|=1<<x
    return r
def n8(f): return f^0xFF if f&1 else f
triv8={n8(x) for x in (0,0xFF,0xAA,0xCC,0xF0,0x55,0x33,0x0F)}
cache={}
def img(f,var,val):
    k=(f,var,val)
    if k not in cache: cache[k]=n8(sub3(f,var,val))
    return cache[k]
def lostc(fam,var,val):
    imgs=set()
    for f in fam:
        x=img(f,var,val)
        if x not in triv8: imgs.add(x)
    return len(fam)-len(imgs)
# spec: list of (var,val,maxlost)
spec=eval(sys.argv[1])
K=7
def succ(fam):
    w=sorted(set(atoms)|set(fam)|{M^f for f in fam})
    out=set()
    for i,u in enumerate(w):
        for v in w[i:]:
            for op in range(16):
                cc=norm(app2(op,u,v))
                if cc not in triv and cc not in fam: out.add(cc)
    return out
level={frozenset()}
for k in range(K):
    t0=time.time()
    new=set()
    for fam in level:
        for cc in succ(fam):
            f2=fam|{cc}
            if len(O-f2)<=K-k-1 and all(lostc(f2,v,c)<=m for v,c,m in spec): new.add(f2)
    level=new
    print(k+1,len(level),round(time.time()-t0,1),flush=True)
sol=[f for f in level if O<=f]
print(len(sol))
