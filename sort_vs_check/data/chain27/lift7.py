import sys,time
from lift5 import *
K_,Gs_=restr.minfam(restr.restrict(2,0))
def lostc(fam,var):
    imgs=set()
    for f in fam:
        x=n8(sub3(f,var,0))
        if x not in triv8: imgs.add(x)
    return len(fam)-len(imgs)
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
                if len(O-f2)<=K-k-1 and lostc(f2,3)<=1 and lostc(f2,2)<=1: new.add(f2)
        level=new; sizes.append(len(level))
    return sizes,[f for f in level if O<=f]
if __name__=="__main__":
    for i in range(6):
        for j in range(3):
            t0=time.time()
            print(i,j,run2(Fs[i],Gs_[j]),round(time.time()-t0,1),flush=True)
