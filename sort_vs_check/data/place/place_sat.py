"""Exact B2 synthesis (multi-output, don't-cares) for PLACE-type problems.
usage: place_sat.py PROB n k G [nopromise]
PROB=slice: inputs n*k data bits (block i, bit j at i*k+j) + n*b advice bits (b=clog2 n, MSB first);
  output r*k+j = bit j of the data block whose rank is r. Care rows: ranks a permutation (promise),
  or (nopromise) all rows with output r = OR_i [rank_i = r] & data_i.
PROB=place: PLACE(n,w=k) of Place.lean: care rows = ranks a permutation that sorts the keys;
  output = sorted keys.
Symmetry breaking (WLOG for a minimum circuit): gates depend on both inputs; every gate is read
or is an output; canonical order (if gate k+1 does not read gate k, pair(k) <=lex pair(k+1))."""
import sys, time, itertools
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc
prob=sys.argv[1]; n,k,G=map(int,sys.argv[2:5]); nop=len(sys.argv)>5
b=max(1,(n-1).bit_length()); NI=n*k+n*b; NO=n*k
def bits(v,m): return [(v>>(m-1-j))&1 for j in range(m)]
rows=[]  # (input bit list, output list)
if prob=='slice' and not nop:
    for perm in itertools.permutations(range(n)):
        for d in range(1<<(n*k)):
            data=bits(d,n*k); adv=sum((bits(perm[i],b) for i in range(n)),[])
            out=[None]*NO
            for i in range(n):
                for j in range(k): out[perm[i]*k+j]=data[i*k+j]
            rows.append((data+adv,out))
elif prob=='slice':
    for a in range(1<<(n*b)):
        adv=bits(a,n*b); rk=[int(''.join(map(str,adv[i*b:(i+1)*b])),2) for i in range(n)]
        for d in range(1<<(n*k)):
            data=bits(d,n*k)
            out=[int(any(rk[i]==r and data[i*k+j] for i in range(n))) for r in range(n) for j in range(k)]
            rows.append((data+adv,out))
else:
    w=k
    for d in range(1<<(n*w)):
        keys=bits(d,n*w); kv=[int(''.join(map(str,keys[i*w:(i+1)*w])),2) for i in range(n)]
        srt=sorted(kv); out=sum((bits(v,w) for v in srt),[])
        for perm in itertools.permutations(range(n)):
            if all(kv[i]<=kv[j] for i in range(n) for j in range(n) if perm[i]<perm[j]):
                adv=sum((bits(perm[i],b) for i in range(n)),[])
                rows.append((keys+adv,out))
R=len(rows)
pool=IDPool(); V=lambda *a: pool.id(a); cl=[]
def val(r,x):
    return V('v',r,x)
for r,(inp,_) in enumerate(rows):
    for i in range(NI): cl.append([val(r,i)] if inp[i] else [-val(r,i)])
pairs={}
for g in range(G):
    x=NI+g; P=[(a,c) for a in range(x) for c in range(a+1,x)]; pairs[x]=P
    sel=[V('s',x,a,c) for a,c in P]; cl+=CardEnc.equals(sel,1,vpool=pool).clauses
    f=lambda p,q,x=x: V('f',x,p,q)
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
for o in range(NO):
    sel=[V('o',o,x) for x in range(nodes)]; cl+=CardEnc.equals(sel,1,vpool=pool).clauses
    for x in range(nodes):
        for r,(_,out) in enumerate(rows):
            if out[o] is None: continue
            cl.append([-V('o',o,x), val(r,x) if out[o] else -val(r,x)])
for g in range(G):
    x=NI+g
    cl.append([V('s',y,a,c) for y in range(x+1,nodes) for (a,c) in pairs[y] if x in (a,c)]+[V('o',o,x) for o in range(NO)])
for g in range(G-1):
    x=NI+g
    for (a,c) in pairs[x]:
        for (d,e_) in pairs[x+1]:
            if (d,e_)<(a,c) and x not in (d,e_): cl.append([-V('s',x,a,c),-V('s',x+1,d,e_)])
t=time.time(); s=Cadical153(bootstrap_with=cl); res=s.solve()
print(f'{prob} n={n} k={k} G={G}{" nopromise" if nop else ""} rows={R}','SAT' if res else 'UNSAT',f'{time.time()-t:.1f}s',flush=True)
if res:
    m=set(v for v in s.get_model() if v>0)
    for g in range(G):
        x=NI+g; ac=[p for p in pairs[x] if V('s',x,*p) in m][0]
        print(' g',x,ac,[int(V('f',x,p,q) in m) for p in (0,1) for q in (0,1)])
    print(' outs',[[x for x in range(nodes) if V('o',o,x) in m][0] for o in range(NO)])
