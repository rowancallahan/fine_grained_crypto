"""enumerate NAND 3-key w=1 sorters of size G (cap on count / time). usage: sat1.py G maxsol [tlimit]"""
import sys, time, json
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand3')
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc
from lib3 import *
G=int(sys.argv[1]); maxsol=int(sys.argv[2]); tl=float(sys.argv[3]) if len(sys.argv)>3 else 500
w=1; N=3; R=8; T=spec(1,0)
pool=IDPool(); V=lambda *a: pool.id(a); cl=[]
val=lambda r,k: V('v',r,k)
for r in range(R):
    for i in range(N): cl.append([val(r,i)] if (r>>i)&1 else [-val(r,i)])
SEL={}
for g in range(G):
    k=N+g; pairs=[(a,b) for a in range(k) for b in range(a,k)]
    sel=[V('s',k,a,b) for a,b in pairs]; SEL[k]=list(zip(pairs,sel)); cl.append(sel); cl.extend(CardEnc.atmost(sel,1,vpool=pool).clauses)
    for (a,b),s in zip(pairs,sel):
        for r in range(R):
            cl += [[-s,val(r,a),val(r,k)],[-s,val(r,b),val(r,k)],[-s,-val(r,a),-val(r,b),-val(r,k)]]
OS=[]
for o in range(N):
    sel=[V('o',o,k) for k in range(N+G)]; cl.append(sel); OS.append(sel)
    for k in range(N+G):
        for r in range(R):
            t=(T[o]>>r)&1; cl.append([-V('o',o,k), val(r,k) if t else -val(r,k)])
# every gate used (by later gate or output)
for k in range(N,N+G):
    users=[V('s',k2,a,b) for k2 in range(k+1,N+G) for (a,b),_ in [((a,b),0) for a,b in [p for p,_ in SEL[k2]] if a==k or b==k]]
    users+=[V('o',o,k) for o in range(N)]
    cl.append(users)
# lex ordering of consecutive independent gates
def lexless(x,y,tag):
    # x<y lexicographically over rows 0..R-1 ; eq_i aux
    eq=[V('eq',tag,i) for i in range(R+1)]; cl.append([eq[0]])
    lt=V('lt',tag)
    # define: first differing row has x=0,y=1
    terms=[]
    for i in range(R):
        d=V('d',tag,i); # d: eq up to i and x_i=0,y_i=1
        cl.append([-d,eq[i]]); cl.append([-d,-x(i)]); cl.append([-d,y(i)])
        cl.append([d,-eq[i],x(i),-y(i)])
        # eq[i+1] <-> eq[i] & (x_i==y_i)
        cl.append([-eq[i+1],eq[i]]); cl.append([-eq[i+1],-x(i),y(i)]) if False else None
        cl.append([-eq[i+1],x(i),-y(i)]); cl.append([-eq[i+1],-x(i),y(i)])
        cl.append([eq[i+1],-eq[i],x(i),y(i)]); cl.append([eq[i+1],-eq[i],-x(i),-y(i)])
        terms.append(d)
    return terms
for k in range(N,N+G-1):
    dep=[V('s',k+1,a,b) for (a,b),_ in SEL[k+1] if a==k or b==k]
    terms=lexless(lambda i,k=k: val(i,k), lambda i,k=k: val(i,k+1), ('lx',k))
    cl.append(dep+terms)
s=Cadical153(bootstrap_with=cl)
t0=time.time(); seen=set(); out=[]
n=0
while n<maxsol and time.time()-t0<tl:
    if not s.solve(): print('exhausted after',n); break
    m=set(x for x in s.get_model() if x>0)
    gl=[]; blk=[]
    for k in range(N,N+G):
        for (a,b),sv in SEL[k]:
            if sv in m: gl.append((a,b)); blk.append(-sv)
    outs=[next(k for k in range(N+G) if V('o',o,k) in m) for o in range(N)]
    for o in range(N): blk.append(-V('o',o,outs[o]))
    s.add_clause(blk); n+=1
    c=Circ(1,gl,outs); assert c.verify()
    key=c.key()
    if key not in seen:
        seen.add(key); out.append(c.to_json())
print('G',G,'found',n,'distinct',len(out),time.time()-t0)
json.dump(out,open(f'w1_sat_{G}.json','w'))
