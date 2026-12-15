"""Enumerate NAND 2-key sorters at width w, size s, blocking function-sets. usage: kill6_sat.py w s maxsol [mask] -> jsonl on stdout"""
import sys, json, time, itertools
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand2')
from pysat.solvers import Solver
from kill6_lib import *

def build(w,s,m=0):
    N=2*w; R=1<<N; W=N+s; T=spec_out(w,m)
    inp=[[(r>>p)&1 for r in range(R)] for p in range(N)]
    cnt=itertools.count(1)
    X={(i,r):next(cnt) for i in range(N,W) for r in range(R)}
    S={(i,j,k):next(cnt) for i in range(N,W) for k in range(i) for j in range(k+1)}
    G={(h,i):next(cnt) for h in range(len(T)) for i in range(W)}
    cl=[]
    def lit(i,r,val):
        if i<N: return inp[i][r]==val
        return X[i,r] if val else -X[i,r]
    for h,t in enumerate(T):
        cl.append([G[h,i] for i in range(W)])
        for i in range(W):
            for r in range(R):
                l=lit(i,r,(t>>r)&1)
                if l is True: continue
                cl.append([-G[h,i]]+([] if l is False else [l]))
    for i in range(N,W):
        sel=[S[i,j,k] for k in range(i) for j in range(k+1)]
        cl.append(sel)
        for a,b in itertools.combinations(sel,2): cl.append([-a,-b])
        for k in range(i):
            for j in range(k+1):
                sv=S[i,j,k]
                for r in range(R):
                    for (cond,outv) in (([(j,1),(k,1)],0),([(j,0)],1),([(k,0)],1)):
                        c=[-sv]; skip=False
                        for (wi,v) in cond:
                            l=lit(wi,r,v)
                            if l is False: skip=True; break
                            if l is True: continue
                            c.append(-l)
                        if skip: continue
                        c.append(X[i,r] if outv else -X[i,r]); cl.append(c)
        use=[S[i2,j,k] for i2 in range(i+1,W) for k in range(i2) for j in range(k+1) if i in (j,k)]
        use+=[G[h,i] for h in range(len(T))]
        cl.append(use)
    for i in range(N,W-1):
        for k in range(i):
            for j in range(k+1):
                for k2 in range(i):
                    for j2 in range(k2+1):
                        if (k2,j2)<(k,j): cl.append([-S[i,j,k],-S[i+1,j2,k2]])
    return N,W,S,G,X,cl,cnt

def run(w,s,maxsol,m=0,tlimit=540):
    N,W,S,G,X,cl,cnt=build(w,s,m); R=1<<N
    sol=Solver(name='cadical153',bootstrap_with=cl); t0=time.time(); out=[]
    while len(out)<maxsol and time.time()-t0<tlimit:
        if not sol.solve(): break
        mdl=set(l for l in sol.get_model() if l>0)
        gates=[]
        for i in range(N,W):
            (j,k),=[(j,k) for k in range(i) for j in range(k+1) if S[i,j,k] in mdl]; gates.append((j,k))
        outs=[[i for i in range(W) if G[h,i] in mdl][0] for h in range(N)]
        c=Circ(w,gates,outs); assert c.verify(m)
        out.append(c)
        funcs=sorted(set(c.tts()[N:]))
        ps=[]
        for f in funcs:
            p=next(cnt); ps.append(p)
            for i in range(N,W):
                mv=next(cnt)
                sol.add_clause([mv]+[(X[i,r] if not (f>>r)&1 else -X[i,r]) for r in range(R)])
                sol.add_clause([-p,-mv])
        sol.add_clause(ps)
    return out, (time.time()-t0)

if __name__=='__main__':
    w,s,maxsol=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); m=int(sys.argv[4]) if len(sys.argv)>4 else 0
    out,t=run(w,s,maxsol,m)
    sys.stderr.write(f'w={w} s={s} mask={m} found={len(out)} time={t:.1f}\n')
    for c in out: print(json.dumps(dict(c.to_json(),mask=m,src=f'sat_s{s}')))
