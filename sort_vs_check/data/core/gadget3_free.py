"""Three-key sorter level, OUTPUT part only (3 sorted bits from level bits + incoming state), with the
state ENCODING CHOSEN BY THE SOLVER: any injective map of the 13 weak orders to k-bit codes.
A size-G UNSAT is a lower bound over all injective k-bit encodings. usage: gadget3_free.py k G0 T"""
import sys, itertools, time, multiprocessing as mp
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc
k=int(sys.argv[1]); G0=int(sys.argv[2]); T=float(sys.argv[3])
WO=sorted({tuple(sorted(set(r)).index(x) for x in r) for r in itertools.product(range(3),repeat=3)})
rows=[]  # (state index, bits, outputs)
for si,rk in enumerate(WO):
    for bits in itertools.product((0,1),repeat=3):
        key=[(rk[i],bits[i]) for i in range(3)]; srt=sorted(range(3),key=lambda i:key[i])
        rows.append((si,bits,[bits[i] for i in srt]))
NI=3+k; R=len(rows)
nz=lambda c: c
def solve(G):
    pool=IDPool(); V=lambda *x: pool.id(x); cl=[]
    val=lambda r,x: V('v',r,x)
    for r,(si,bits,_) in enumerate(rows):
        for i in range(3): cl.append([val(r,i)] if bits[i] else [-val(r,i)])
        for b in range(k):  # state input bit = encoding variable
            cl+= [[-val(r,3+b),V('E',si,b)],[val(r,3+b),-V('E',si,b)]]
    for s1,s2 in itertools.combinations(range(13),2):  # injective
        d=[V('d',s1,s2,b) for b in range(k)]; cl.append(d)
        for b in range(k): cl+=[[-d[b],V('E',s1,b),V('E',s2,b)],[-d[b],-V('E',s1,b),-V('E',s2,b)]]
    pairs={}
    for g in range(G):
        x=NI+g; P=[(a,c) for a in range(x) for c in range(a+1,x)]; pairs[x]=P
        sel=[V('s',x,a,c) for a,c in P]; cl.extend(CardEnc.equals(sel,1,vpool=pool).clauses)
        f=lambda p,q,x=x: V('f',x,p,q); cl.append([-f(0,0)])
        for (a,c),s in zip(P,sel):
            for r in range(R):
                for p in (0,1):
                    for q in (0,1):
                        A=val(r,a) if p else -val(r,a); B=val(r,c) if q else -val(r,c)
                        cl.append([-s,-A,-B,-f(p,q),val(r,x)]); cl.append([-s,-A,-B,f(p,q),-val(r,x)])
    nodes=NI+G
    for o in range(3):  # output o = some node (gate or input, any polarity)
        sel=[V('o',o,x,pol) for x in range(nodes) for pol in (0,1)]; cl.extend(CardEnc.equals(sel,1,vpool=pool).clauses)
        for x in range(nodes):
            for pol in (0,1):
                for r,(_,_,out) in enumerate(rows): cl.append([-V('o',o,x,pol), val(r,x) if out[o]^pol else -val(r,x)])
    return Cadical153(bootstrap_with=cl).solve()
def w(G,q): q.put(solve(G))
print(f'free-encoding output part, k={k} state bits, rows={R}',flush=True)
for G in range(G0,40):
    t0=time.time(); q=mp.Queue(); p=mp.Process(target=w,args=(G,q)); p.start(); p.join(T)
    if p.is_alive(): p.terminate(); print(f'  G={G} TIMEOUT {T}s'); print('RESULT >=',G); break
    r=q.get(); print(f'  G={G} {"SAT" if r else "UNSAT"} {time.time()-t0:.1f}s',flush=True)
    if r: print('RESULT',G); break
