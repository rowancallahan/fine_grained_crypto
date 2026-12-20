"""quadrant view in (x,y)=(a0,b0): f -> (f00,f01,f10,f11) over the low bits. affine in (x,y): f00^f01^f10^f11 == 0.
For every AND-type gate with both inputs affine (and not a literal reader of x,y) whose output is not affine:
do its inputs merge under the tie (c=0: p00 ~ q00; c=1: p11 ~ q11)?"""
import pickle,glob; from tk import *
from collections import Counter
fams={}
for fn in glob.glob('/tmp/claude-0/s/601994350410/scratchpad/sort23_*.pkl'): fams.update(pickle.load(open(fn,'rb')))
n=6; XOR=(1,1,0)
def quad(t):
    q=[]
    for xy in range(4):
        s=0
        for r in range(16):
            row=xy|(r<<2)
            if (t>>row)&1: s|=1<<r
        q.append(s)
    return q   # index xy: bit0=x, bit1=y
F16=(1<<16)-1
nrm=lambda s: (~s&F16) if s&1 else s
T=Counter(); FAM=Counter(); BAD=0
for f,g in fams.items():
    tts=lib.evalc(n,g); Q=[quad(t) for t in tts]
    aff=lambda k: (Q[k][0]^Q[k][1]^Q[k][2]^Q[k][3])==0
    cnt=0; merged=0
    for k,(a,b,op) in enumerate(g):
        node=n+k
        if op==XOR or a in (0,1) or b in (0,1): continue
        if aff(a) and aff(b) and not aff(node):
            cnt+=1
            m0 = nrm(Q[a][0])==nrm(Q[b][0]); m1 = nrm(Q[a][3])==nrm(Q[b][3])
            T[(m0,m1)]+=1; merged+= (m0 or m1)
    FAM[(cnt,merged)]+=1
print('AND-type gates, both inputs affine in (a0,b0), output non-affine: (merge at c=0, merge at c=1): count',sorted(T.items()))
print('per family (#such gates, #merging at some c):',sorted(FAM.items()))
