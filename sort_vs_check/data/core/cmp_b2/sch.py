import numpy as np, itertools, sys
from functools import lru_cache
def LE(w):
    n=2*w
    t=np.zeros((2,)*n,dtype=bool)
    for x in itertools.product((0,1),repeat=n):
        a=int(''.join(map(str,x[:w])),2); b=int(''.join(map(str,x[w:])),2)
        t[x]= a<=b
    return t
def key(t): return (t.ndim,t.tobytes())
def restrict(t,i,c): return np.take(t,c,axis=i)
def pairprop(t):
    n=t.ndim; bad=[]
    for i in range(n):
        for j in range(i+1,n):
            s=set()
            for ci in (0,1):
                for cj in (0,1):
                    u=np.take(np.take(t,cj,axis=j),ci,axis=i)
                    s.add(u.tobytes())
            if len(s)<3: bad.append((i,j,len(s)))
    return bad
def run(w,minn=3):
    f=LE(w)
    # universe of all subcube restrictions
    U={}
    stack=[f]; U[key(f)]=f
    while stack:
        t=stack.pop()
        if t.ndim<=minn: continue
        for i in range(t.ndim):
            for c in (0,1):
                r=restrict(t,i,c); k=key(r)
                if k not in U: U[k]=r; stack.append(r)
    return f,U
def gfp(f,U,minn=3,varcond=True):
    S={k for k,t in U.items() if t.ndim>=minn and not pairprop(t)}
    changed=True
    while changed:
        changed=False
        for k in list(S):
            t=U[k]; n=t.ndim
            if n==minn: continue
            ok=True
            for i in range(n):
                for j in range(i+1,n):
                    for ci in (0,1):
                        for cj in (0,1):
                            a=key(restrict(t,i,ci)); b=key(restrict(t,j,cj))
                            # restrict(t,j,cj) with index j in t
                            if a not in S and b not in S: ok=False;break
                        if not ok:break
                    if not ok:break
                if not ok:break
            if not ok: S.discard(k); changed=True
    return S
if __name__=="__main__":
    for w in range(2,5):
        f,U=run(w)
        bad=pairprop(f)
        print("w",w,"LE pair-bad:",bad,"universe",len(U))
        S=gfp(f,U)
        print("  Q23 restrictions:",sum(1 for k,t in U.items() if t.ndim>=3 and not pairprop(t)),"gfp size",len(S),"LE in gfp:",key(f) in S)
