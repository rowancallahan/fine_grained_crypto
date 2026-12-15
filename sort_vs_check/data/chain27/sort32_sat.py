"""[sort32 variant: first gate pinned to one of Astra's 12 symmetry orbits (key permutation +
complement-all-inputs; data/astra/sort32/README.md); adjacent-pair ordering starts at g=1.]
Exact B2 gate minimum (outputs up to complement; constant/literal outputs dropped) of a
3-key sorter residual with some key bits fixed. Keys MSB first, width W.
usage: resid_sat.py W FIX G [cube=K]   FIX = comma list key.bit=val, e.g. 0.0=0,1.0=0,0.1=0
Symmetry breaking (WLOG): normal gates, nondegenerate, every gate read or an output, canonical order."""
import sys, time
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc
W=int(sys.argv[1]); fix={tuple(map(int,k.split('.'))):int(v) for k,v in (x.split('=') for x in sys.argv[2].split(',') if x)}
G=int(sys.argv[3]); cube=[int(a[5:]) for a in sys.argv[4:] if a.startswith('cube=')]
free=[(i,j) for i in range(3) for j in range(W) if (i,j) not in fix]; NI=len(free)
rows=[]; outs_all=[]
for r in range(1<<NI):
    bit={**fix}; 
    for t,(i,j) in enumerate(free): bit[(i,j)]=(r>>(NI-1-t))&1
    keys=sorted(sum(bit[(i,j)]<<(W-1-j) for j in range(W)) for i in range(3))
    outs_all.append([(k>>(W-1-j))&1 for k in keys for j in range(W)])
    rows.append([bit[f] for f in free])
cols={}
for o in range(3*W):
    col=tuple(outs_all[r][o] for r in range(len(rows)))
    nc=col if col[0]==0 else tuple(1-x for x in col)
    if len(set(col))==1: continue
    if any(nc==tuple(rows[r][t] if rows[0][t]==0 else 1-rows[r][t] for r in range(len(rows))) for t in range(NI)): continue
    cols[nc]=o
targets=list(cols); NO=len(targets); R=len(rows)
print(f'W={W} fix={sys.argv[2]} inputs={NI} {free} nontrivial outputs={NO}',flush=True)
pool=IDPool(); V=lambda *x: pool.id(x); cl=[]
val=lambda r,x: V('v',r,x)
for r in range(R):
    for i in range(NI): cl.append([val(r,i)] if rows[r][i] else [-val(r,i)])
pairs={}
for g in range(G):
    x=NI+g; P=[(a,c) for a in range(x) for c in range(a+1,x)]; pairs[x]=P
    sel=[V('s',x,a,c) for a,c in P]; cl+=CardEnc.equals(sel,1,vpool=pool).clauses
    f=lambda p,q,x=x: V('f',x,p,q)
    cl.append([-f(0,0)])
    e=[V('e1',x,q) for q in (0,1)]; cl.append(e)
    for q in (0,1): cl+=[[-e[q],f(0,q),f(1,q)],[-e[q],-f(0,q),-f(1,q)]]
    e2=[V('e2',x,p) for p in (0,1)]; cl.append(e2)
    for p in (0,1): cl+=[[-e2[p],f(p,0),f(p,1)],[-e2[p],-f(p,0),-f(p,1)]]
    for (a,c),s in zip(P,sel):
        for r in range(R):
            for p in (0,1):
                for q in (0,1):
                    A=val(r,a) if p else -val(r,a); B=val(r,c) if q else -val(r,c)
                    cl.append([-s,-A,-B,-f(p,q),val(r,x)]); cl.append([-s,-A,-B,f(p,q),-val(r,x)])
nodes=NI+G
for o,col in enumerate(targets):
    sel=[V('o',o,x) for x in range(NI,nodes)]; cl+=CardEnc.equals(sel,1,vpool=pool).clauses
    for x in range(NI,nodes):
        for r in range(R): cl.append([-V('o',o,x), val(r,x) if col[r] else -val(r,x)])  # normal gates: col[0]=0
for g in range(G):
    x=NI+g
    cl.append([V('s',y,a,c) for y in range(x+1,nodes) for (a,c) in pairs[y] if x in (a,c)]+[V('o',o,x) for o in range(NO)])
for g in range(1,G-1):
    x=NI+g
    for (a,c) in pairs[x]:
        for (d,e_) in pairs[x+1]:
            if (d,e_)<(a,c) and x not in (d,e_): cl.append([-V('s',x,a,c),-V('s',x+1,d,e_)])
import first_gate
assert W == 2 and not fix and len(cube) == 1 and 0 <= cube[0] < 12
representative, _ = list(first_gate.orbits())[cube[0]]
cl.extend(first_gate.clauses(V, representative))
t0=time.time(); s=Cadical153(bootstrap_with=cl); res=s.solve()
print('G=',G,'SAT' if res else 'UNSAT',f'{time.time()-t0:.1f}s',flush=True)
