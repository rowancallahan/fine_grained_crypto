"""iso_build.py -- construct a full 3-key, 2-bit sorter family S whose restriction to top_i = top_a = 0 is an 'isolated mask'
(single reader class G = t' xor h, no TwoKill), by the guarded-mux construction of ISOMASK_PAPER.md section 7."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'keyfix'))
from iso import *
AND=(0,0,0,1);OR=(0,1,1,1);XOR=(0,1,1,0);ANB=(0,0,1,0);NOR=(1,0,0,0);ORN=(1,0,1,1);NAND=(1,1,1,0);BNA=(0,1,0,0)
n=6; C=Cube(n)
T=[C.X[0],C.X[2],C.X[4]]; L=[C.X[1],C.X[3],C.X[5]]

class Fam:
    """records a straight-line program: wires 0..5 inputs, -1 = constant 0, then gates; set = members (gate results that are not atoms)."""
    def __init__(s):
        s.gates=[]; s.idx={C.X[v]:v for v in range(n)}; s.idx[0]=-1; s.set=set()
    def add(s,op,a,b):
        f=C.gate(op,a,b)
        if f in s.idx: return f
        s.gates.append((tuple(op),s.idx[a],s.idx[b])); s.idx[f]=n+len(s.gates)-1; s.set.add(f)
        return f
    def circuit(s,outs):
        return {'n':3,'w':2,'gates':[list(g) for g in s.gates],'outputs':[s.idx[o] for o in outs]}

def sorted_targets():
    outs=[]
    for rank in range(3):
        for bit in range(2):
            tt=0
            for k in range(64):
                keys=[(k>>(5-2*i-1))&1 for i in range(3)]  # placeholder
            outs.append(0)
    # compute properly
    outs=[0]*6
    for k in range(64):
        keys=[((k>>(5-2*i))&1)*2+((k>>(4-2*i))&1) for i in range(3)]
        sk=sorted(keys)
        for rank in range(3):
            for bit in range(2):
                if (sk[rank]>>(1-bit))&1: outs[2*rank+bit]|=1<<k
    return outs
TARG=sorted_targets()

def build(guard_atoms=True, variant='xor'):
    F=Fam()
    tq=T[2]; p=L[0]; q=L[1]; r=L[2]
    # ---- A: the S3-level design (functions of t', p, q, r only) ----
    h=F.add(OR,p,q); pq=F.add(AND,p,q)
    if variant=='xor':
        G=F.add(XOR,tq,h)
        u1=F.add(ORN,p,q); z3=F.add(ANB,u1,r); X=F.add(AND,G,z3); Omin=F.add(ANB,pq,X)
        z=F.add(NOR,r,pq); Y=F.add(AND,G,z); Omid=F.add(ANB,h,Y)
        z2=F.add(XOR,h,r); W=F.add(AND,G,z2); Omax=F.add(OR,r,W)
    else:   # AND-type reader G = h & ~t'
        G=F.add(ANB,h,tq)
        X=F.add(ANB,G,r); Omin=F.add(ANB,pq,X)
        z=F.add(NOR,r,pq); Y=F.add(AND,G,z); Omid=F.add(XOR,h,Y)
        Omax=F.add(OR,r,G)
    A=[0,Omin,0,Omid,tq,Omax]            # top outputs: min.top=0, mid.top=0, max.top=t'
    # ---- B: a correct sorter (comparator network), guarded by sigma = top_i | top_a ----
    sigma=F.add(OR,T[0],T[1])
    # build B on guarded wires
    import kf
    bd=kf.B(3,2)
    for (i,j) in kf.NETS[3]:
        Ai=[ [2*i,2*i+1], [2*j,2*j+1] ]
    # keep wires as list per key (MSB first), apply network via comparator()
    keys=[[2*k,2*k+1] for k in range(3)]
    for (i,j) in kf.NETS[3]:
        mn,mx=kf.comparator(bd,keys[i],keys[j]); keys[i]=mn; keys[j]=mx
    outs=[w for k in keys for w in k]
    # evaluate B symbolically with guards
    val={}
    for v in range(6):
        val[v]=F.add(AND,sigma,C.X[v]) if guard_atoms else C.X[v]
    for gi,(op,a,b) in enumerate(bd.g):
        u=val[a] if a!=-1 else 0; v_=val[b] if b!=-1 else 0
        c_=F.add(op,u,v_)
        val[6+gi]=F.add(AND,sigma,c_)
    # ---- mux ----
    nsig_pass=[]
    Out=[]
    # top outputs are functions of the three tops alone: AND3, MAJ3, OR3 computed directly (no guard/mux)
    t01=F.add(AND,T[0],T[1]); o01=F.add(OR,T[0],T[1])
    topout={0:F.add(AND,t01,T[2]), 2:F.add(OR,t01,F.add(AND,o01,T[2])), 4:F.add(OR,o01,T[2])}
    for pidx in range(6):
        if pidx in topout: Out.append(topout[pidx]); continue
        a_=A[pidx]
        n_=F.add(ANB,a_,sigma)          # a & ~sigma
        o=F.add(OR,n_,val[outs[pidx]])
        Out.append(o)
    return F,Out

if __name__=='__main__':
    variant=sys.argv[1] if len(sys.argv)>1 else 'xor'
    F,Out=build(variant=variant)
    print('members',len(F.set),'N(S)=',Ncls(C,F.set))
    print('sorter ok:',[Out[i]==TARG[i] for i in range(6)])
    import json
    json.dump(F.circuit(Out),open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'isolated_example_%s.json'%variant),'w'))
