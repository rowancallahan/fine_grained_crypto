import sys,time
from lift4lib import *
from lift5 import sub3,n8,triv8
def lostc(fam,var):
    imgs=set()
    for f in fam:
        x=n8(sub3(f,var,0))
        if x not in triv8: imgs.add(x)
    return len(fam)-len(imgs)
vars_=[int(x) for x in sys.argv[1].split(',')] if len(sys.argv)>1 and sys.argv[1] else []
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
            if len(O-f2)<=K-k-1 and all(lostc(f2,v)<=1 for v in vars_): new.add(f2)
    level=new
    print(k+1,len(level),round(time.time()-t0,1),flush=True)
print(len([f for f in level if O<=f]))
