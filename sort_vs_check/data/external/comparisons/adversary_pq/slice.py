import itertools, sys, time
from pysat.solvers import Cadical153
mode = sys.argv[1]; kmax=int(sys.argv[2]); kmin=int(sys.argv[3]) if len(sys.argv)>3 else 1
def outs(a,b,c,s1,s2):
    m,M = (b,a) if s2 else (a,b)
    return (c,m,M) if s1 else (m,M,c)
rows=list(itertools.product((0,1),repeat=5))
def fval(f,s1,s2): return (f>>(2*s1+s2))&1
if mode=='free': funcs=list(range(1,15))
elif mode=='min4': funcs=[1,2,4,8]     # minterms only
else: funcs=[0b1100,0b1010]            # raw s1,s2
inputs=[lambda r:r[0],lambda r:r[1],lambda r:r[2]]+[(lambda f:(lambda r:fval(f,r[3],r[4])))(f) for f in funcs]
NI=len(inputs); R=len(rows)
def solve(k):
    s=Cadical153(); n=[0]
    def new(): n[0]+=1; return n[0]
    val={}
    W=NI+k
    for w in range(W):
        for ri,r in enumerate(rows):
            v=new(); val[(w,ri)]=v
            if w<NI: s.add_clause([v if inputs[w](r) else -v])
    t={g:[new() for _ in range(4)] for g in range(NI,W)}
    for g in range(NI,W):
        sel={(j1,j2):new() for j1 in range(g) for j2 in range(j1+1,g)}
        s.add_clause(list(sel.values()))
        for (j1,j2),v in sel.items():
            for ri in range(R):
                for x in (0,1):
                    for y in (0,1):
                        base=[-v,(-val[(j1,ri)] if x else val[(j1,ri)]),(-val[(j2,ri)] if y else val[(j2,ri)])]
                        s.add_clause(base+[-val[(g,ri)],t[g][2*x+y]])
                        s.add_clause(base+[val[(g,ri)],-t[g][2*x+y]])
    for o in range(3):
        sel=[new() for _ in range(W)]
        s.add_clause(sel)
        for w in range(W):
            for ri,r in enumerate(rows):
                tgt=outs(*r)[o]
                s.add_clause([-sel[w], val[(w,ri)] if tgt else -val[(w,ri)]])
    # all gates used? not needed (minimality by increasing k)
    ok=s.solve()
    return ok
for k in range(kmin,kmax+1):
    t0=time.time(); ok=solve(k); print(mode,'k=',k,ok,round(time.time()-t0,1),flush=True)
    if ok: break
