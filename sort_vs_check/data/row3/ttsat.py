"""Exact B2 size of a single-output function given as a python lambda over N inputs. usage: ttsat.py name G"""
import sys
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc
FUN={
 # 2-bit block of a comparator: inputs a1 a0 b1 b0 c (bit order: var0=a1,1=a0,2=b1,3=b0,4=c); out = [a<b] or (a==b and c)
 'blk2': (5, lambda v: int((2*v[0]+v[1] < 2*v[2]+v[3]) or (2*v[0]+v[1]==2*v[2]+v[3] and v[4]))),
 'blk3': (7, lambda v: int((4*v[0]+2*v[1]+v[2] < 4*v[3]+2*v[4]+v[5]) or (4*v[0]+2*v[1]+v[2]==4*v[3]+2*v[4]+v[5] and v[6]))),
 'blk1': (3, lambda v: int(v[0]<v[1] or (v[0]==v[1] and v[2]))),
}
name,G=sys.argv[1],int(sys.argv[2]); N,fn=FUN[name]; R=1<<N
tgt=[fn([(r>>i)&1 for i in range(N)]) for r in range(R)]
pool=IDPool(); V=lambda *a: pool.id(a); cl=[]; val=lambda r,k: V('v',r,k)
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
                    cl.append([-s,-A,-B,-f(p,q),val(r,k)]); cl.append([-s,-A,-B,f(p,q),-val(r,k)])
for r in range(R): cl.append([val(r,N+G-1)] if tgt[r] else [-val(r,N+G-1)])
s=Cadical153(bootstrap_with=cl); res=s.solve()
print(name,G,'SAT' if res else 'UNSAT',flush=True)
if res:
    m=set(x for x in s.get_model() if x>0)
    for g in range(G):
        k=N+g; ab=next((a,b) for a in range(k) for b in range(a+1,k) if V('s',k,a,b) in m)
        print('  g%d = f%s(%d,%d)'%(k,''.join(str(int(V('f',k,p,q) in m)) for p in (0,1) for q in (0,1)),*ab))
