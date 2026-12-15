"""Exact B2 circuit search for the sortedness checker. usage: b2sat.py n w G
Gates: arbitrary 2-input functions (4 tt bits, non-degenerate not enforced). SAT => prints gates."""
import sys
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc
n,w,G=map(int,sys.argv[1:4]); N=n*w; R=1<<N
def keys(r): return [sum(((r>>(i*w+j))&1)<<(w-1-j) for j in range(w)) for i in range(n)]
tgt=[int(keys(r)==sorted(keys(r))) for r in range(R)]
pool=IDPool(); V=lambda *a: pool.id(a); cl=[]
val=lambda r,k: V('v',r,k)
for r in range(R):
    for i in range(N): cl.append([val(r,i)] if (r>>i)&1 else [-val(r,i)])
for g in range(G):
    k=N+g; pairs=[(a,b) for a in range(k) for b in range(a+1,k)]
    sel=[V('s',k,a,b) for a,b in pairs]; cl.append(sel); cl.extend(CardEnc.atmost(sel,1,vpool=pool).clauses)
    f=lambda p,q: V('f',k,p,q)
    for (a,b),s in zip(pairs,sel):
        for r in range(R):
            for p in (0,1):
                for q in (0,1):
                    A=val(r,a) if p else -val(r,a); B=val(r,b) if q else -val(r,b)
                    # s & a=p & b=q -> v_k = f(p,q)
                    cl.append([-s,-A,-B,-f(p,q),val(r,k)]); cl.append([-s,-A,-B,f(p,q),-val(r,k)])
    cl.append([-f(0,0)])   # normal gates (f(0,0)=0) WLOG up to output negation is not free; keep general below
    cl.pop()
# output: last gate (WLOG), possibly negated is not allowed: B2 output negation costs nothing? use last gate exactly
for r in range(R): cl.append([val(r,N+G-1)] if tgt[r] else [-val(r,N+G-1)])
s=Cadical153(bootstrap_with=cl); res=s.solve()
print('check',n,w,G,'SAT' if res else 'UNSAT',flush=True)
if res:
    m=set(x for x in s.get_model() if x>0)
    for g in range(G):
        k=N+g
        ab=next((a,b) for a in range(k) for b in range(a+1,k) if V('s',k,a,b) in m)
        tt=[int(V('f',k,p,q) in m) for p in (0,1) for q in (0,1)]
        print(' g%d = f%s(%d,%d)'%(k,''.join(map(str,tt)),*ab))
