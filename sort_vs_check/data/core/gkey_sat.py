"""G_key(w): minimum number of gates in a circuit that computes all 3w sorted output bits of three
w-bit keys (a,b,c), where the only real inputs are the w bits of c and EVERY function of (a,b) is a
free input. (The gates of any sorter that depend on c form such a circuit; so SORT(3,w) >= G_key(w).)
Each gate reads at least one c-dependent wire (a c bit or an earlier gate); its other input is a
c bit, an earlier gate, or a fresh free function F(a,b) (one per gate, chosen by the solver).
Outputs up to complement. usage: gkey_sat.py w G0 T [cube=K]"""
import sys, itertools, time, multiprocessing as mp
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc
w=int(sys.argv[1]); G0=int(sys.argv[2]); T=float(sys.argv[3])
cube=[int(x[5:]) for x in sys.argv[4:] if x.startswith('cube=')]
rows=[]
for ab in range(1<<(2*w)):
    a,b=ab>>w, ab&((1<<w)-1)
    for c in range(1<<w):
        srt=sorted([a,b,c]); out=[(k>>(w-1-j))&1 for k in srt for j in range(w)]
        rows.append((ab,[(c>>(w-1-j))&1 for j in range(w)],out))
R=len(rows); NO=3*w; AB=1<<(2*w)
def solve(G):
    pool=IDPool(); V=lambda *x: pool.id(x); cl=[]
    val=lambda r,x: V('v',r,x)   # nodes 0..w-1 = c bits, w.. = gates
    for r,(ab,cb,_) in enumerate(rows):
        for j in range(w): cl.append([val(r,j)] if cb[j] else [-val(r,j)])
    for g in range(G):
        x=w+g; srcs=list(range(x)); FREE='F'
        opts=[(p,q) for p in srcs for q in srcs if p<q]+[(p,FREE) for p in srcs]
        sel=[V('s',x,o) for o in opts]; cl.extend(CardEnc.equals(sel,1,vpool=pool).clauses)
        f=lambda p,q,x=x: V('f',x,p,q); cl.append([-f(0,0)])
        e=[V('e1',x,q) for q in (0,1)]; cl.append(e)
        for q in (0,1): cl.extend([[-e[q],f(0,q),f(1,q)],[-e[q],-f(0,q),-f(1,q)]])
        e2=[V('e2',x,p) for p in (0,1)]; cl.append(e2)
        for p in (0,1): cl.extend([[-e2[p],f(p,0),f(p,1)],[-e2[p],-f(p,0),-f(p,1)]])
        for o,s in zip(opts,sel):
            p,q=o
            for r,(ab,_,_) in enumerate(rows):
                Bv=V('F',x,ab) if q==FREE else val(r,q)
                for pv in (0,1):
                    for qv in (0,1):
                        A=val(r,p) if pv else -val(r,p); B=Bv if qv else -Bv
                        cl.append([-s,-A,-B,-f(pv,qv),val(r,x)]); cl.append([-s,-A,-B,f(pv,qv),-val(r,x)])
        if g==0 and cube: cl.append([sel[cube[0]]])
    nodes=w+G
    for o in range(NO):
        sel=[V('o',o,x,pol) for x in range(w,nodes) for pol in (0,1)]; cl.extend(CardEnc.equals(sel,1,vpool=pool).clauses)
        for x in range(w,nodes):
            for pol in (0,1):
                for r,(_,_,out) in enumerate(rows): cl.append([-V('o',o,x,pol), val(r,x) if out[o]^pol else -val(r,x)])
    for g in range(G):  # every gate read or an output
        x=w+g
        cl.append([V('s',y,o) for y in range(x+1,nodes) for o in ([(p,q) for p in range(y) for q in range(y) if p<q]+[(p,'F') for p in range(y)]) if x in o]+[V('o',o,x,p) for o in range(NO) for p in (0,1)])
    S=Cadical153(bootstrap_with=cl)
    if not S.solve(): return False
    m=set(l for l in S.get_model() if l>0); T=lambda *x: pool.id(x) in m
    gates=[]
    for g in range(G):
        x=w+g; o=[o for o in [(p,q) for p in range(x) for q in range(x) if p<q]+[(p,'F') for p in range(x)] if T('s',x,o)]
        assert len(o)==1; gates.append((x,o[0],{(p,q):T('f',x,p,q) for p in (0,1) for q in (0,1)}))
    for ab,cb,out in rows:   # independent simulation of the decoded circuit
        v=list(cb)
        for x,(p,q),tt in gates: v.append(tt[(v[p], T('F',x,ab) if q=='F' else v[q])])
        for o in range(NO):
            xs=[(x,pol) for x in range(w,w+G) for pol in (0,1) if T('o',o,x,pol)]
            assert len(xs)==1 and v[xs[0][0]]^xs[0][1]==out[o]
    print('  verified circuit:',[(x,pq,''.join(str(int(tt[k])) for k in sorted(tt))) for x,pq,tt in gates],flush=True)
    return True
def wk(G,q): q.put(solve(G))
print(f'G_key w={w} rows={R} outputs={NO} cube={cube}',flush=True)
for G in range(G0,60):
    t0=time.time(); q=mp.Queue(); p=mp.Process(target=wk,args=(G,q)); p.start(); p.join(T)
    if p.is_alive(): p.terminate(); print(f'  G={G} TIMEOUT {T}s'); print('RESULT >=',G); break
    r=q.get(); print(f'  G={G} {"SAT" if r else "UNSAT"} {time.time()-t0:.1f}s',flush=True)
    if r: print('RESULT',G); break
