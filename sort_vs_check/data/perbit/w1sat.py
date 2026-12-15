"""Enumerate NAND threshold sorters (n inputs, w=1) of size G with SAT; block each found gate-function set.
usage: w1sat.py n G maxsol out.jsonl"""
import sys,json
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc
n,G,K,out=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]
N=n; R=1<<N
def tg(r): c=bin(r).count('1'); return [int(i>=n-c) for i in range(n)]   # ascending sorted bits
pool=IDPool(); V=lambda *a: pool.id(a); cl=[]
val=lambda r,k: V('v',r,k)
for r in range(R):
    for i in range(N): cl.append([val(r,i)] if (r>>i)&1 else [-val(r,i)])
for g in range(G):
    k=N+g; pairs=[(a,b) for a in range(k) for b in range(a,k)]
    sel=[V('s',k,a,b) for a,b in pairs]; cl.append(sel); cl.extend(CardEnc.atmost(sel,1,vpool=pool).clauses)
    for (a,b),s in zip(pairs,sel):
        for r in range(R):
            cl+=[[-s,val(r,a),val(r,k)],[-s,val(r,b),val(r,k)],[-s,-val(r,a),-val(r,b),-val(r,k)]]
    if g<G-1:  # each gate used later or is an output (weak symmetry breaking)
        pass
for o in range(n):
    sel=[V('o',o,k) for k in range(N+G)]; cl.append(sel)
    for k in range(N+G):
        for r in range(R):
            cl.append([-V('o',o,k), val(r,k) if tg(r)[o] else -val(r,k)])
s=Cadical153(bootstrap_with=cl); cnt=0
f=open(out,'a')
while cnt<K and s.solve():
    m=set(x for x in s.get_model() if x>0)
    gl=[next((a,b) for a in range(N+g) for b in range(a,N+g) if V('s',N+g,a,b) in m) for g in range(G)]
    outs=[next(k for k in range(N+G) if V('o',o,k) in m) for o in range(n)]
    f.write(json.dumps({'n':n,'G':G,'gates':gl,'outs':outs})+'\n'); f.flush(); cnt+=1
    # block this exact truth-table vector of gates (by value bits)
    s.add_clause([-val(r,k) if val(r,k) in m else val(r,k) for k in range(N,N+G) for r in range(R)])
print(n,G,'found',cnt,flush=True)
