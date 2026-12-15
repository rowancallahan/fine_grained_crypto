import numpy as np, itertools, sys
from sch import LE, key, restrict
sys.setrecursionlimit(100000)
def reduce_ess(t):
    # remove inessential vars
    i=0
    while i<t.ndim:
        if np.array_equal(np.take(t,0,axis=i),np.take(t,1,axis=i)):
            t=np.take(t,0,axis=i)
        else: i+=1
    return t
memo={}
import os
K2=int(os.environ.get("K2","2"));KC=int(os.environ.get("KC","2"))
def classes(t,i,j):
    sub={}
    cl=[]
    for ci in (0,1):
        for cj in (0,1):
            u=np.take(np.take(t,cj,axis=j),ci,axis=i)
            cl.append(u)
    reps=[]; idx=[]
    for u in cl:
        for r,v in enumerate(reps):
            if np.array_equal(u,v): idx.append(r);break
        else: reps.append(u); idx.append(len(reps)-1)
    return reps,idx
def merge(t,i,j,idx):
    # F(e,z): e=1 iff class idx==1 ; place e at position i, remove j
    n=t.ndim
    # build new table by evaluating
    # take slices: F(e=0)=rep of class0, F(e=1)=rep of class1
    reps=[]
    for ci in (0,1):
        for cj in (0,1):
            pass
    # pick representative per class
    r0=None;r1=None
    k=0
    for ci in (0,1):
        for cj in (0,1):
            u=np.take(np.take(t,cj,axis=j),ci,axis=i)
            if idx[k]==0 and r0 is None: r0=u
            if idx[k]==1 and r1 is None: r1=u
            k+=1
    return np.stack([r0,r1],axis=0)  # new axis 0 = e, remaining z in order
def L(t):
    t=reduce_ess(t)
    n=t.ndim
    if n<=1: return 0
    if n==2: return 1
    k=key(t)
    if k in memo: return memo[k]
    base=n-1
    best_min=None
    for i in range(n):
        for j in range(i+1,n):
            reps,idx=classes(t,i,j)
            opts=[]
            for x in (i,j):
                v=K2+max(L(restrict(t,x,c)) for c in (0,1))
                opts.append(v)
            val=min(opts)
            if len(reps)<=2:
                F=merge(t,i,j,idx)
                mv=1+L(F)
                sizes=sorted([idx.count(0),idx.count(1)])
                if sizes==[2,2]:
                    fv=KC+max(L(restrict(F,0,0)),L(restrict(F,0,1)))
                else:
                    sing=idx.index(0) if idx.count(0)==1 else idx.index(1)
                    ci,cj=divmod(sing,2)   # singleton point (x_i=ci,x_j=cj)
                    # controlling constants: x_i = 1-ci ; x_j = 1-cj
                    fv=KC+max(L(restrict(t,i,1-ci)),L(restrict(t,j,1-cj)))
                cfg=max(mv,fv)
                val=min(val,cfg)
            if best_min is None or val<best_min: best_min=val
    res=max(base,best_min)
    memo[k]=res
    return res
if __name__=="__main__":
    for w in range(1,5):
        print(w,L(LE(w)),"textbook",2*w-1,"target",4*w-3,flush=True)
