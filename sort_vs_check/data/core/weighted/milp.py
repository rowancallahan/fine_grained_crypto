"""weighted class count for the three-key top step.
Phi(F) = sum of weights of classes. Constraint: each family F at w>=2 has a top tie (a0=b0=c0=c, c in {0,1})
with Phi(F) - Phi(F|tie) >= STEP; each family at w=1 has Phi >= BASE. Data closed under top ties.
usage: milp.py MODE [STEP] [BASE] [TL]; MODE = fn (one weight per (w,function)) or a feature-set name."""
import sys, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
from common import *
from feats import FEATS, feat
MODE=sys.argv[1]; STEP=float(sys.argv[2]) if len(sys.argv)>2 else 8; BASE=float(sys.argv[3]) if len(sys.argv)>3 else 6
TL=float(sys.argv[4]) if len(sys.argv)>4 else 600
data,resid=load('closed')
fams=list(data)
key=(lambda w,c:(w,c)) if MODE=='fn' else (lambda w,c:(w>=2,)+feat(c,w,FEATS[MODE]))
K={}
for w,f in fams:
    for c in f: K.setdefault(key(w,c),len(K))
nx=len(K); hi=[(w,f) for w,f in fams if w>=2]; ny=2*len(hi)
print(MODE,'families',len(fams),'w>=2',len(hi),'weight vars',nx,flush=True)
rows=[];lb=[];ub=[]
A=lil_matrix((len(hi)*3+len(fams),nx+ny)); r=0
for i,(w,f) in enumerate(hi):
    for j,rf in enumerate(resid[(w,f)]):
        for c in f: A[r,K[key(w,c)]]+=1
        for c in rf: A[r,K[key(w-1,c)]]-=1
        M=STEP+len(rf); A[r,nx+2*i+j]=-M; lb.append(STEP-M); ub.append(np.inf); r+=1
    A[r,nx+2*i]=1; A[r,nx+2*i+1]=1; lb.append(1); ub.append(np.inf); r+=1
for w,f in fams:
    if w==1:
        for c in f: A[r,K[key(1,c)]]+=1
        lb.append(BASE); ub.append(np.inf); r+=1
A=A[:r].tocsr()
cost=np.concatenate([-np.ones(nx),np.zeros(ny)])   # maximise total weight (stay close to the plain count)
t0=time.time()
res=milp(cost,constraints=LinearConstraint(A,lb,ub),integrality=np.concatenate([np.zeros(nx),np.ones(ny)]),
         bounds=Bounds(0,1),options={'time_limit':TL,'disp':False})
print('status',res.status,res.message,round(time.time()-t0,1),'s',flush=True)
if res.x is not None:
    x=res.x[:nx]; inv={v:k for k,v in K.items()}
    zero=[inv[i] for i in range(nx) if x[i]<0.5]; frac=[inv[i] for i in range(nx) if 1e-6<x[i]<1-1e-6]
    print('weights<0.5:',len(zero),'fractional:',len(frac),'of',nx)
    save('milp_'+MODE,(K,x))
