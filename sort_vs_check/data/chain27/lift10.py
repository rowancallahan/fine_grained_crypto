import sys,time,pickle
from lift4lib import *
from lift9help import *
Fs=pickle.load(open('fam3_6.pkl','rb'))
spec=eval(sys.argv[1]); fi=int(sys.argv[2])
F=set(Fs[fi])|triv8
K=7
def succ(fam):
    w=sorted(set(atoms)|set(fam)|{M^f for f in fam})
    out=set()
    for i,u in enumerate(w):
        for v in w[i:]:
            for op in range(16):
                cc=norm(app2(op,u,v))
                if cc not in triv and cc not in fam and img(cc,3,0) in F: out.add(cc)
    return out
level={frozenset()}
for k in range(K):
    t0=time.time(); new=set()
    for fam in level:
        for cc in succ(fam):
            f2=fam|{cc}
            if len(O-f2)<=K-k-1 and all(lostc(f2,v,c)<=m for v,c,m in spec): new.add(f2)
    level=new
    print(k+1,len(level),round(time.time()-t0,1),flush=True)
print(len([f for f in level if O<=f]))
