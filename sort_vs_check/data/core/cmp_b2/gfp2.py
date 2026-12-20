from sch import *
def gfp_exists(U,minn=4):
    S={k for k,t in U.items() if t.ndim>=minn and not pairprop(t)}
    ch=True
    while ch:
        ch=False
        for k in list(S):
            t=U[k]
            if t.ndim==minn: continue   # base: 4 vars (pair prop => >=? gates) handled by induction base
            for i in range(t.ndim):
                if not any(key(restrict(t,i,c)) in S for c in (0,1)):
                    S.discard(k); ch=True; break
    return S
for w in range(2,6):
    f,U=run(w,minn=3)
    S=gfp_exists(U)
    lsb=restrict(f,w-1,1) # a_lsb=1
    print(w,"universe",len(U),"Q23 n>=4:",sum(1 for t in U.values() if t.ndim>=4 and not pairprop(t)),"gfp∃",len(S),
          "LE|a_lsb=1 in gfp:",key(lsb) in S, "ndim",lsb.ndim)
    # largest member
    print("   member n's:",sorted(U[k].ndim for k in S))
