import sys,time,pickle
from lift4lib import *
from lift9help import *
Fs=pickle.load(open('fam3_6.pkl','rb'))
A15=set()
for F in Fs: A15|=set(F)
A15|=triv8
K=7
def succ(seq):
    fam=set(seq)
    w=sorted(set(atoms)|fam|{M^f for f in fam})
    out=set()
    for i,u in enumerate(w):
        for v in w[i:]:
            for op in range(16):
                cc=norm(app2(op,u,v))
                if cc not in triv and cc not in fam and img(cc,3,0) in A15: out.add(cc)
    return out
level=[()]
for k in range(K):
    new=[]
    for seq in level:
        for cc in succ(seq):
            s2=seq+(cc,)
            if len(O-set(s2))<=K-k-1 and lostc(s2,3,0)<=1: new.append(s2)
    level=new
    print(k+1,len(level),flush=True)
print(len([f for f in level if O<=set(f)]))
