"""Min class count N (= B2 gates, outputs up to complement, literals free) of Astra's five-input
residual (data/astra/muxsearch/README.md): inputs (y,B,a,b,c); outputs q=y&B, r=!y&B and the three
low outputs of the table there. usage: five_sat.py G [nohigh] [qr] [cube=K]
qr: WLOG gates 0,1 are q=y&B, r=!y&B read directly from inputs (a gate computing q can always be
replaced by one reading y,B). cube=K: gate 2 uses pair number K (cube split for parallel runs).
Symmetry breaking (WLOG): normal gates, nondegenerate, every gate read or an output, canonical order."""
import sys, time
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc
G=int(sys.argv[1]); args=sys.argv[2:]; nohigh='nohigh' in args; QR='qr' in args; NI=5
cube=[int(a[5:]) for a in args if a.startswith('cube=')]
def F(y,B,a,b,c):
    if (y,B)==(0,0): low=[a&b&c,(a&b)|(a&c)|(b&c),a|b|c]
    elif (y,B)==(0,1): low=[a&c,a|c,b]
    elif (y,B)==(1,0): low=[a&b,a|b,c]
    else: low=[a,b,c]
    return low if nohigh else [y&B,(1-y)&B]+low
rows=[]
for r in range(32):
    x=[(r>>(4-i))&1 for i in range(5)]; rows.append((x,F(*x)))
NO=len(rows[0][1])
pool=IDPool(); V=lambda *x: pool.id(x); cl=[]
val=lambda r,x: V('v',r,x)
for r,(inp,_) in enumerate(rows):
    for i in range(NI): cl.append([val(r,i)] if inp[i] else [-val(r,i)])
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
        for r in range(len(rows)):
            for p in (0,1):
                for q in (0,1):
                    A=val(r,a) if p else -val(r,a); B=val(r,c) if q else -val(r,c)
                    cl.append([-s,-A,-B,-f(p,q),val(r,x)]); cl.append([-s,-A,-B,f(p,q),-val(r,x)])
nodes=NI+G
for o in range(NO):
    sel=[V('o',o,x,pol) for x in range(nodes) for pol in (0,1)]; cl+=CardEnc.equals(sel,1,vpool=pool).clauses
    for x in range(nodes):
        for pol in (0,1):
            for r,(_,out) in enumerate(rows):
                cl.append([-V('o',o,x,pol), val(r,x) if out[o]^pol else -val(r,x)])
for g in range(G):
    x=NI+g
    cl.append([V('s',y,a,c) for y in range(x+1,nodes) for (a,c) in pairs[y] if x in (a,c)]+[V('o',o,x,p) for o in range(NO) for p in (0,1)])
for g in range(G-1):
    x=NI+g
    for (a,c) in pairs[x]:
        for (d,e_) in pairs[x+1]:
            if (d,e_)<(a,c) and x not in (d,e_): cl.append([-V('s',x,a,c),-V('s',x+1,d,e_)])
if QR:
    y,B=0,1
    cl.append([V('s',NI,y,B)]); cl+=[[-V('f',NI,0,0)],[-V('f',NI,0,1)],[-V('f',NI,1,0)],[V('f',NI,1,1)]]
    cl.append([V('s',NI+1,y,B)]); cl+=[[-V('f',NI+1,0,0)],[V('f',NI+1,0,1)],[-V('f',NI+1,1,0)],[-V('f',NI+1,1,1)]]
for K in cube:
    cl.append([V('s',NI+2,*pairs[NI+2][K])])
t0=time.time(); s=Cadical153(bootstrap_with=cl); res=s.solve()
print('five',' '.join(args) or 'full','G=',G,'SAT' if res else 'UNSAT',f'{time.time()-t0:.1f}s',flush=True)
if res:
    m=set(v for v in s.get_model() if v>0)
    for g in range(G):
        x=NI+g; ac=[p for p in pairs[x] if V('s',x,*p) in m][0]
        print(' g',x,ac,[int(V('f',x,p,q) in m) for p in (0,1) for q in (0,1)])
    print(' outs',[[ (x,p) for x in range(nodes) for p in (0,1) if V('o',o,x,p) in m][0] for o in range(NO)])
