import sys,time,pickle
from lift4lib import *
from lift9help import *
Fs=pickle.load(open('fam3_6.pkl','rb'))
canon=int(sys.argv[2])
fi=int(sys.argv[1])
F=set(Fs[fi])|triv8
K=7
def cands(seq):
    fam=set(seq)
    w=sorted(set(atoms)|fam|{M^f for f in fam})
    out=set()
    for i,u in enumerate(w):
        for v in w[i:]:
            for op in range(16):
                cc=norm(app2(op,u,v))
                if cc not in triv and cc not in fam and img(cc,3,0) in F: out.add(cc)
    return out
level=[()]
tot=0
for k in range(K):
    new=[]
    for seq in level:
        cs=cands(seq)
        for cc in cs:
            s2=seq+(cc,)
            if canon and len(seq)>=1:
                prev=seq[-1]
                # cc constructible from seq[:-1]?
                if cc in cands(seq[:-1]) and not (prev<cc): continue
            if len(O-set(s2))<=K-k-1 and lostc(s2,3,0)<=1: new.append(s2)
    level=new
    print(k+1,len(level),flush=True)
