"""Exact B2 size of LE(w)=[a<=b], two w-bit keys MSB first (inputs a_0..a_{w-1}, b_0..). usage: cmp_sat.py w G
Symmetry breaking (all WLOG for a minimum circuit): output = last gate; non-output gates normal (f(0,0)=0,
negations pushed to readers); every gate depends on both inputs; every non-output gate is read;
gates ordered: if gate k+1 does not read gate k, pair(k) <=lex pair(k+1)."""
import sys, time
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc
w,G=map(int,sys.argv[1:3]); FO=int(sys.argv[3]) if len(sys.argv)>3 else 99; FOSET=None; SHAPE=(len(sys.argv)>4 and sys.argv[4]=='shapeA'); N=2*w; R=1<<N
def le(r):
    a=sum(((r>>j)&1)<<(w-1-j) for j in range(w)); b=sum(((r>>(w+j))&1)<<(w-1-j) for j in range(w)); return int(a<=b)
pool=IDPool(); V=lambda *a: pool.id(a); cl=[]
def val(r,k): return V('v',r,k)
for r in range(R):
    for i in range(N): cl.append([val(r,i)] if (r>>i)&1 else [-val(r,i)])
pairs={}
for g in range(G):
    k=N+g; P=[(a,b) for a in range(k) for b in range(a+1,k)]; pairs[k]=P
    sel=[V('s',k,a,b) for a,b in P]; cl.append(sel); cl+=CardEnc.equals(sel,1,vpool=pool).clauses
    f=lambda p,q,k=k: V('f',k,p,q)
    if g<G-1: cl.append([-f(0,0)])
    # nondegenerate: depends on first and second input
    cl.append([f(0,0),f(1,0)]); cl.append([-f(0,0),-f(1,0)]) if False else None
    for (x,y) in [((0,0),(1,0)),((0,1),(1,1))]: pass
    d1=V('d1',k); d2=V('d2',k)
    # depends on input1: f(0,q)!=f(1,q) for some q
    e=[V('e1',k,q) for q in (0,1)]; cl.append(e)
    for q in (0,1): cl+= [[-e[q],f(0,q),f(1,q)],[-e[q],-f(0,q),-f(1,q)]]
    e2=[V('e2',k,p) for p in (0,1)]; cl.append(e2)
    for p in (0,1): cl+= [[-e2[p],f(p,0),f(p,1)],[-e2[p],-f(p,0),-f(p,1)]]
    for (a,b),s in zip(P,sel):
        for r in range(R):
            for p in (0,1):
                for q in (0,1):
                    A=val(r,a) if p else -val(r,a); B=val(r,b) if q else -val(r,b)
                    cl.append([-s,-A,-B,-f(p,q),val(r,k)]); cl.append([-s,-A,-B,f(p,q),-val(r,k)])
# every non-output gate read
for g in range(G-1):
    k=N+g; cl.append([V('s',j,a,b) for j in range(k+1,N+G) for (a,b) in pairs[j] if k in (a,b)])
# every input read (LE depends on all inputs)
for i in range(N): cl.append([V('s',j,a,b) for j in range(N,N+G) for (a,b) in pairs[j] if i in (a,b)])

# fan-out cap on selected inputs
for i in range(N):
    if FOSET is not None and i not in FOSET: continue
    rd=[V('s',j,a,b) for j in range(N,N+G) for (a,b) in pairs[j] if i in (a,b)]
    if len(rd)>FO: cl+=CardEnc.atmost(rd,FO,vpool=pool).clauses

# shape A: every gate reading two INPUT wires has both inputs of fan-out 1 and itself fan-out 1
if SHAPE:
    def readers(k): return [V('s',j,a,b) for j in range(N,N+G) for (a,b) in pairs[j] if k in (a,b)]
    amo={}
    for k in range(N+G-1):
        m=V('amo',k); amo[k]=m
        rd=readers(k)
        for x in range(len(rd)):
            for y in range(x+1,len(rd)): cl.append([-m,-rd[x],-rd[y]])
    for j in range(N,N+G):
        for (a,b) in pairs[j]:
            if a<N and b<N:
                cl+= [[-V('s',j,a,b),amo[a]],[-V('s',j,a,b),amo[b]]]
                if j<N+G-1: cl.append([-V('s',j,a,b),amo[j]])
# ordering
for g in range(G-1):
    k=N+g; k2=k+1
    for i1,(a,b) in enumerate(pairs[k]):
        for (c,d) in pairs[k2]:
            if (c,d)<(a,b) and k not in (c,d): cl.append([-V('s',k,a,b),-V('s',k2,c,d)])
for r in range(R): cl.append([val(r,N+G-1)] if le(r) else [-val(r,N+G-1)])
t=time.time(); s=Cadical153(bootstrap_with=cl); res=s.solve()
print(f'cmp w={w} G={G}','SAT' if res else 'UNSAT',f'{time.time()-t:.1f}s',flush=True)
if res:
    m=set(x for x in s.get_model() if x>0)
    for g in range(G):
        k=N+g; ab=[p for p in pairs[k] if V('s',k,*p) in m][0]
        print(k,ab,[int(V('f',k,p,q) in m) for p in (0,1) for q in (0,1)])
