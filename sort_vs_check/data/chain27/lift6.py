import sys,time
from lift5 import *
def run2(F,G,K=7):
    A=set(search(F,G))
    def succ(fam):
        w=sorted(set(atoms)|set(fam)|{M^f for f in fam})
        out=set()
        for i,u in enumerate(w):
            for v in w[i:]:
                for op in range(16):
                    cc=norm(app2(op,u,v))
                    if cc in A and cc not in fam: out.add(cc)
        return out
    level={frozenset()}; sizes=[]
    for k in range(K):
        new=set()
        for fam in level:
            for cc in succ(fam):
                f2=fam|{cc}
                if len(O-f2)<=K-k-1: new.add(f2)
        level=new; sizes.append(len(level))
    return sizes,[f for f in level if O<=f]
i=int(sys.argv[1]); j=int(sys.argv[2])
t0=time.time()
Fs_=Fs; 
K_,Gs_=restr.minfam(restr.restrict(2,0))
print(i,j,run2(Fs_[i],Gs_[j]),time.time()-t0)
