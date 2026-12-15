"""SAT search for NAND sorter(2,w) (function-set model: all gates non-atom, pairwise distinct) with few dying gates
under the peel a0=b0=v (layer 0).  usage: kill6_cex.py w G K [v] [maxsol]  -> SAT/UNSAT, solutions jsonl on stdout"""
import sys, json, time, itertools
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand2')
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from kill6_lib import *
from kill6_sat import build

def run(w,G,K,v=0,maxsol=1,tlimit=500):
    N,W,S,Gv,X,cl,cnt=build(w,G); R=1<<N
    inp=[[(r>>p)&1 for r in range(R)] for p in range(N)]
    top=next(cnt)-1; pool=IDPool(start_from=top+1)
    nv=lambda: pool.id(object())
    gates=list(range(N,W))
    for i in gates:
        cl.append([X[i,r] for r in range(R)]); cl.append([-X[i,r] for r in range(R)])
        for p in range(N): cl.append([(-X[i,r] if inp[p][r] else X[i,r]) for r in range(R)])
    for i,j in itertools.combinations(gates,2):
        ds=[]
        for r in range(R):
            d=nv(); ds.append(d)
            cl+= [[-d,X[i,r],X[j,r]],[-d,-X[i,r],-X[j,r]]]
        cl.append(ds)
    # peel rows: bit0=v, bit w=v, remaining vars: indices in rem
    rem=[p for p in range(N) if p not in (0,w)]
    rows=[]
    for t in range(1<<len(rem)):
        r=(v<<0)|(v<<w)
        for k,p in enumerate(rem):
            if (t>>k)&1: r|=1<<p
        rows.append(r)
    pats=[]
    for t in range(1<<(1<<len(rem))):  # all functions of remaining vars -> only atoms
        pass
    atoms=[[0]*len(rows),[1]*len(rows)]+[[(t>>k)&1 for t in range(len(rows))] for k in range(len(rem))]
    dead={}
    for i in gates:
        d=nv(); dead[i]=d
        for P in atoms:
            cl.append([d]+[(-X[i,r] if P[t] else X[i,r]) for t,r in enumerate(rows)])
    dl=[dead[i] for i in gates]
    cl+=CardEnc.atmost(dl,K,vpool=pool,encoding=EncType.seqcounter).clauses
    sol=Solver(name='cadical153',bootstrap_with=cl); out=[]; t0=time.time()
    while len(out)<maxsol and time.time()-t0<tlimit:
        if not sol.solve(): break
        m=set(l for l in sol.get_model() if l>0)
        gl=[]
        for i in range(N,W):
            (j,k),=[(j,k) for k in range(i) for j in range(k+1) if S[i,j,k] in m]; gl.append((j,k))
        outs=[[i for i in range(W) if Gv[h,i] in m][0] for h in range(N)]
        c=Circ(w,gl,outs); assert c.verify()
        out.append(c)
        sol.add_clause([-S[N+gi,j,k] for gi,(j,k) in enumerate(gl)])
    return out, time.time()-t0, (len(out)==0 and time.time()-t0<tlimit)

if __name__=='__main__':
    w,G,K=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); v=int(sys.argv[4]) if len(sys.argv)>4 else 0
    ms=int(sys.argv[5]) if len(sys.argv)>5 else 1
    out,t,uns=run(w,G,K,v,ms)
    print(f'w={w} G={G} dead<={K} v={v}: {"UNSAT" if uns else ("SAT" if out else "TIMEOUT")} n={len(out)} t={t:.1f}',flush=True)
    for c in out: print(json.dumps(c.to_json()))
